import QG.Scalar.Scattering.Trees.Expansion.FastTreeScale
import QG.Scalar.Scattering.SoftLimits.Marks.FieldDilation

/-! Return to the original dates and the laboratory normalisation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel

open Boson Boson.TensorTests Fields

open private dilation_average_change from QG.Scalar.Scattering.SoftLimits.Marks.FieldDilation

namespace FastTreeLayout
variable (L : FastTreeLayout) (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (s : Spins 7) (X Y Z : FastTreeArrow)
    (σ : Equiv.Perm (Fin 2)) (τ : Equiv.Perm (Fin 3))

/-- A summand of the laboratory pairing with the given intermediate
occupation and external permutations. -/
def pairing (C : Finset (Fin 7)) (j : ℕ) (r r' : ℝ) (u : Sector 2) (v : Sector 3) : ℂ :=
  ∫ k, L.phase C r r' k * L.amplitude c cut D s X Y Z σ τ j 1 u v k

private theorem weight {a : ℝ} (ha : 0 < a) :
    ((a ^ Module.finrank ℝ (Shell 4) : ℝ) : ℂ) *
      (((a⁻¹ * Real.sqrt a⁻¹) ^ 2 : ℝ) : ℂ) * (((a⁻¹ * Real.sqrt a⁻¹) ^ 3 : ℝ) : ℂ) =
        (a : ℂ)^3 * (Real.sqrt a : ℂ)^3 := by
  have hdim : Module.finrank ℝ (Shell 4) = 12 := by
    simp [Shell,Module.finrank_pi_fintype]
  rw [hdim, Real.sqrt_inv]
  have he : a^12 * (a⁻¹ * (Real.sqrt a)⁻¹)^2 * (a⁻¹ * (Real.sqrt a)⁻¹)^3 =
      a^3 * (Real.sqrt a)^3 := by
    have h := Real.sqrt_pos.mpr ha
    field_simp
    rw [show Real.sqrt a ^ 8 = a^4 by rw [show 8 = 2 * 4 by rfl,pow_mul, Real.sq_sqrt ha.le]]
  exact_mod_cast he

variable {L s} {P : Set (Shell 2)} {Q : Set (Shell 3)} {F : Set (Sector 2)}
    {G : Set (Sector 3)} {a : ℕ → ℝ} {t : ℕ → Dates}

/-- Four independent volume factors, five external half densities
and three cubic coefficients give exactly the third power. -/
theorem Fits.dilate (h : L.Fits s) (C : Finset (Fin 7)) (j : ℕ) (r r' : ℝ)
    {a : ℝ} (ha : 0 < a) (u : Sector 2) (v : Sector 3) :
    L.pairing c cut D s X Y Z σ τ C j r r' (rescalePacket a u) (rescalePacket a v) / (a : ℂ)^3 =
      ∫ k, L.phase C (a*r) (a*r') k * L.amplitude c cut D s X Y Z σ τ j a u v k := by
  rw [div_eq_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha.ne')),← integral_mul_const]
  unfold pairing
  rw [← dilation_average_change _ ha]
  apply integral_congr_ae
  filter_upwards [h.product_scale c cut D X Y Z j ha] with k hk
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ),smul_eq_mul,phase_scale _ _ _ _ ha,
    FastTreeLayout.amplitude,fastTreeTrial_scale _ _ _ _ _ _ ha,map_mul,Complex.conj_ofReal]
  rw [← hk]
  linear_combination (L.phase C (a*r) (a*r') k *
    L.product c cut D s X Y Z j 1 (a • k) *
    fastCubicTrial c σ u (fastTreePacket L.neg L.input k) (s ∘ L.input) *
    conj (fastCubicTrial c τ v (fastTreePacket L.neg L.output k) (s ∘ L.output))) * weight ha

theorem Fits.pairing (h : L.Fits s) (ht : fastDates a t) (ha : ∀ j, 0 < a j)
    (out : Bool) (C : Finset (Fin 7))
    (hard : Hard P Q) (hF : SmoothPackets c F P) (hG : SmoothPackets c G Q)
    {u : ℕ → Sector 2} {v : ℕ → Sector 3} (hu : ∀ j, u j ∈ F) (hv : ∀ j, v j ∈ G) :
    let r := fun j => if out then (t j).outgoing else (t j).incoming
    let r' := fun j => if out then (t j).incoming else (t j).outgoing
    Tendsto (fun j => L.pairing c cut D s X Y Z σ τ C j (r j) (r' j)
      (rescalePacket (a j) (u j)) (rescalePacket (a j) (v j)) / (a j : ℂ)^3) atTop (𝓝 0) := by
  intro r r'
  refine (h.limit c cut D X Y Z σ τ ht out C hard hF hG hu hv).congr fun j => ?_
  exact (h.dilate c cut D X Y Z σ τ C j (r j) (r' j) (ha j) (u j) (v j)).symm

end FastTreeLayout

end QG.Scalar.Scattering
