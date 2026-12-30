import QG.Scalar.Scattering.DatedPackets.DatedScalarRow

/-! The two ordered tensor entries in relative coordinates, including
the spectator, the free wait and both Bose normalizations. -/

noncomputable section

open Filter MeasureTheory Finset
open scoped InnerProductSpace Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Canonical

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w} {S : Sectors x.H} {T B : Op x.H}
    {n m : ℕ} {Γ : Fin 2 → Spectrum x.H}
    {cut : ShearCut} {D : RareGapCut} {b : ℕ} {E r R L M ρ τ : ℝ}

/-- The two active inputs can enter the integral in either order. -/
def datedJoinOrder (σ : Equiv.Perm (Fin 3)) (rev : Bool) : Equiv.Perm (Fin 3) :=
  if rev then σ * Equiv.swap 0 1 else σ

def datedJoinShear (c : Constants) (j : Fin 3 → MarkKind) (σ : Equiv.Perm (Fin 3))
    (rev : Bool) : ℂ :=
  datedBoseFactor 3 1 * ((if rev then datedTensorRight j σ else datedTensorLeft j σ) * (6/c.hbar))

def datedJoinGap (c : Constants) : ℂ :=
  datedBoseFactor 3 1 * (-(2 : ℂ)⁻¹ * (c.hbar : ℂ)⁻¹)

/-- The Cartesian row of the count-two coefficient of the tensor triple. -/
def datedTensorRow (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (L τ : ℝ) (j : Fin 3 → MarkKind) (G : Sector 3) : Sector 2 :=
  fun q s => ∑ σ : Equiv.Perm (Fin 3), ∑ π : Equiv.Perm (Fin 2), ∑ rev : Bool, ∑ a, ∑ d,
    datedTensorIntegral c cut D L τ (π 0) s (datedJoinShear c j σ rev) (datedJoinGap c) a d
      (datedOrder (datedJoinOrder σ rev) G) q

private theorem datedTensor_scale_integral (b : Fin 2) (s : Spins 2) (α β z : ℂ)
    (a d : Axis × Axis) (G : Sector 3) (q : Shell 2) :
    z * datedTensorIntegral c cut D L τ b s α β a d G q =
      datedTensorIntegral c cut D L τ b s (z*α) (z*β) a d G q := by
  unfold datedTensorIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases h : ∃ l, s l = sc
  · simp [fastTensorBranch, fastTensorKernel, datedTensorWeight, h]
  · simp only [fastTensorBranch, fastTensorKernel, datedTensorWeight, ite_eq_right h]
    ring

private theorem datedSlot_one (π : Equiv.Perm (Fin 2)) (A : Sector 1) (g : Amp)
    (q : Shell 2) (s : Spins 2) :
    datedSlot τ A g (q ∘ π) (s ∘ π) =
      cis (τ*‖q (π 0)‖) * A (fun _ => q (π 0)) (fun _ => s (π 0)) *
        g (q (Fin.rev (π 0))) (s (Fin.rev (π 0))) := by
  have he : ∀ i j : Fin 2, i ≠ j → j = Fin.rev i := by decide
  rw [← he (π 0) (π 1) (π.injective.ne (by decide))]
  have hcast : ∀ i : Fin 1, Fin.castAdd 1 i = 0 := by decide
  simp only [datedSlot, addSlot, oneBody, Function.comp_apply, hcast, Fin.sum_univ_one,
    show Fin.natAdd 1 (0 : Fin 1) = 1 by rfl]

private theorem datedJoin_product (σ : Equiv.Perm (Fin 3)) (g : Fin 3 → Amp) :
    datedOrder (datedJoinOrder σ false) (productLabel g) = productLabel ![g (σ 0),g (σ 1),g (σ 2)] ∧
    datedOrder (datedJoinOrder σ true) (productLabel g) = productLabel ![g (σ 1),g (σ 0),g (σ 2)] := by
  rw [datedOrder_product, datedOrder_product]
  constructor <;> apply congrArg productLabel <;> funext i <;> fin_cases i <;> rfl

theorem DatedActive.tensorRow (h : DatedActive p S T B cut D E r R L)
    (hB : DatedGapSum x S Γ b E B) (hb : 1 ≤ b) (hF : x.F = S.fock c.hbar)
    {j : Fin 3 → MarkKind} (C : DatedFlightColumns z S T j) (P : DatedResidueMaps z j M ρ)
    (t : ℝ) (g : Fin 3 → Amp) (hg : ∀ i, Amplitude (g i))
    (hs : ∀ i, TensorOnly (g i)) (hband : ∀ i, inBand r R (g i)) :
    x.F.wave 2 (C.scaledFirst B P L t 2 (invariant c (productLabel g))) =ᵐ[volume]
      datedTensorRow c cut D L (L⁻¹*t) j (productLabel g) := by
  obtain ⟨y,hy,hw⟩ := h.triple hB hb hF C P t g hg hs hband
  have he (σ : Equiv.Perm (Fin 3)) (π : Equiv.Perm (Fin 2)) :=
    (hy σ).phase (hs (σ 2)) (π 0)
  filter_upwards [hw, ae_all_iff.mpr (fun σ => ae_all_iff.mpr (he σ))] with q hq hphase
  funext s
  rw [hq s, datedTensorRow]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun π _ => ?_
  rw [datedSlot_one, hphase σ π s, Fintype.sum_bool, (datedJoin_product σ g).1,
    (datedJoin_product σ g).2, mul_add, add_comm]
  simp only [datedJoinShear, datedJoinGap, Bool.false_eq_true, ite_false, ite_true,
    mul_sum, datedTensor_scale_integral]

end QG.Scalar.Scattering
