import QG.Scalar.Scattering.DatedPackets.FieldJoinRule
import QG.Scalar.Scattering.DatedPackets.FieldTangentLimit
import QG.Scalar.Scattering.Products.FieldGroupSupport
import QG.Scalar.Scattering.Collision.Generators.CountAnalytic

/-! The projected binary product rule implies the differentiated product
rule at every length. One spare count on each nonempty subproduct
suffices to apply the generator before the next join. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition

open private fieldProductList fieldProductList_low fieldProductList_pair
  from QG.Scalar.Scattering.Products.FieldProduct
open private fieldTangentList from QG.Scalar.Scattering.DatedPackets.FieldTangent
open private config_total from QG.Boson.Removal.Extension

variable {c : Constants} {x : Realized c} {n : ℕ} {S : Sectors x.H}
    {A : Op x.H} {D E L : ℝ}

private theorem fieldJoinError_bound (R : ℕ) {u v : ℝ → x.H.E}
    (hu : ∃ C, ∀ t, ‖u t‖ ≤ C) (hv : ∃ C, ∀ t, ‖v t‖ ≤ C) :
    ∃ B : ℝ, ∀ t, ‖fieldJoinError S R A (u t) (v t)‖ ≤ B := by
  obtain ⟨C,hC⟩ := hu
  obtain ⟨K,hK⟩ := hv
  have hc := (norm_nonneg _).trans (hC 0)
  have hk := (norm_nonneg _).trans (hK 0)
  let M := ‖fieldJoin S R R‖
  have hM : 0 ≤ M := norm_nonneg (fieldJoin S R R)
  refine ⟨‖A‖ * (M * (K*C)) + M * (K*(‖A‖*C)) + M * (C*(‖A‖*K)), fun t => ?_⟩
  unfold fieldJoinError
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((fieldAttach_bound S _ _ _).trans ?_)
      (norm_nonneg _))) ((fieldAttach_bound S _ _ _).trans ?_))) ((fieldAttach_bound S _ _ _).trans ?_))
  · exact mul_le_mul_of_nonneg_left (mul_le_mul (hK t) (hC t) (norm_nonneg _) hk) hM
  · exact mul_le_mul_of_nonneg_left (mul_le_mul (hK t)
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)))
      (norm_nonneg _) hk) hM
  · exact mul_le_mul_of_nonneg_left (mul_le_mul (hC t)
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK t) (norm_nonneg _)))
      (norm_nonneg _) hc) hM

private theorem fieldJoin_energy_sub {u v : x.H.E}
    (hu : boundedEnergy x D u) (hv : boundedEnergy x D v) : boundedEnergy x D (u-v) := by
  unfold boundedEnergy at *
  rw [map_sub, hu, hv]

private theorem fieldJoin_norm_rule (hF : x.F = S.fock c.hbar)
    (h : FieldJoinRule x S D A) (hE : 0 ≤ E) (hEL : E ≤ L) (hD : E+L ≤ D)
    (hA : ∀ u, boundedEnergy x E u → boundedEnergy x L (A u))
    {r s : ℕ} {u v : ℝ → x.H.E}
    (hu : FieldFlightProduct x S r u) (hv : FieldFlightProduct x S s v)
    (hU : ∀ t, boundedEnergy x E (u t)) (hV : ∀ t, boundedEnergy x E (v t))
    (hUV : ∀ t, boundedEnergy x E (fieldMultiply S r s (u t) (v t)))
    (hAu : ∀ t, A (u t) ∈ orderedLow S r) (hAv : ∀ t, A (v t) ∈ orderedLow S s) :
    Tendsto (fun t => A (fieldMultiply S r s (u t) (v t)) -
      fieldMultiply S r s (A (u t)) (v t) - fieldMultiply S r s (u t) (A (v t)))
      (cocompact ℝ) (𝓝 0) := by
  let R := r+s+2
  let z (t : ℝ) := fieldJoinError S R A (u t) (v t)
  have hJ (t : ℝ) :
      fieldAttach S R (v t) (u t) = fieldMultiply S r s (u t) (v t) := by
    rw [fieldAttach_eq S (hv.low hF t) (hu.low hF t) (by dsimp [R]; omega)
      (by dsimp [R]; omega), fieldJoin_comm S (hv.low hF t) (hu.low hF t)]
    rfl
  have hz (t : ℝ) :
      z t = A (fieldMultiply S r s (u t) (v t)) -
        fieldMultiply S r s (A (u t)) (v t) - fieldMultiply S r s (u t) (A (v t)) := by
    dsimp only [z, fieldJoinError]
    rw [hJ,
      fieldAttach_eq S (hv.low hF t) (hAu t) (by dsimp [R]; omega) (by dsimp [R]; omega),
      fieldJoin_comm S (hv.low hF t) (hAu t),
      fieldAttach_eq S (hu.low hF t) (hAv t) (by dsimp [R]; omega) (by dsimp [R]; omega)]
    rfl
  have hZ (t) : boundedEnergy x D (z t) := by
    rw [hz]
    exact fieldJoin_energy_sub (fieldJoin_energy_sub
      (boundedEnergy_mono (by linarith : L ≤ D) (hA _ (hUV t)))
      (boundedEnergy_mono (by linarith : L+E ≤ D)
        (fieldJoin_energy_fixed S hF r s (hA _ (hU t)) (hV t))))
      (boundedEnergy_mono hD (fieldJoin_energy_fixed S hF r s (hU t) (hA _ (hV t))))
  have hED : E ≤ D := by linarith
  have ht : Tendsto (fun t => ⟪z t,z t⟫_ℂ) (cocompact ℝ) (𝓝 0) :=
    h r s R le_rfl u v z hu hv (fun t => boundedEnergy_mono hED (hU t))
      (fun t => boundedEnergy_mono hED (hV t)) (fun t => by rw [hJ]; exact boundedEnergy_mono hED (hUV t))
      hZ (fieldJoinError_bound _ hu.bounded hv.bounded)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.ofReal_eq_complex_ofReal,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    norm_zero, Real.sqrt_zero, hz] using ht.norm.sqrt

private theorem fieldJoin_vac_flight (hF : x.F = S.fock c.hbar) (t : ℝ) :
    fieldFlight x t S.vac = S.vac := by
  apply S.ext
  intro k
  have hw := fieldFlight_wave x k S.vac t
  rw [hF] at hw
  change ∀ᵐ a ∂volume, S.wave k (fieldFlight x t S.vac) a =
    forward c.hbar t ‖(freeTotal c.hbar a).2‖ • S.wave k S.vac a at hw
  by_cases hk : k = 0
  · subst k
    filter_upwards [hw] with a ha
    simpa [freeTotal_space, forward] using ha
  · filter_upwards [hw, vacuum_positive (S.fock c.hbar) hk] with a hw' ha
    change S.wave k S.vac a = 0 at ha
    rw [hw', ha, smul_zero]

private theorem fieldJoin_flightProduct (hF : x.F = S.fock c.hbar)
    {r : ℕ} {v : Fin n → x.H.E} (hv : ∀ i, v i ∈ orderedLow S r) (l : List (Fin n)) :
    FieldFlightProduct x S (r*l.length)
      (fun t => fieldProductList S r (fun i => fieldFlight x t (v i)) l) := by
  induction l with
  | nil =>
    simpa only [List.length_nil, mul_zero, fieldProductList, fieldJoin_vac_flight hF] using
      (FieldFlightProduct.flight (x := x) S.vac (orderedLow_vac S))
  | cons i l ih =>
    rw [List.length_cons, Nat.mul_succ]
    exact ih.join (.flight _ (hv i))

private theorem fieldJoin_flightEnergy (hF : x.F = S.fock c.hbar)
    (r : ℕ) {v : Fin n → x.H.E} (hv : ∀ i, boundedEnergy x D (v i))
    (l : List (Fin n)) (t : ℝ) :
    boundedEnergy x (l.length * D)
      (fieldProductList S r (fun i => fieldFlight x t (v i)) l) := by
  induction l with
  | nil =>
    have h := fieldGroup_energy_fixed S hF 0 (Fin.elim0 : Fin 0 → x.H.E) t (D := D)
      (fun i => Fin.elim0 i)
    simpa only [fieldGroup, Finset.univ_eq_empty, fieldProduct_empty, List.length_nil,
      fieldProductList, boundedEnergy] using h
  | cons i l ih =>
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact fieldJoin_energy_fixed S hF _ _ ih (fieldFlight_energy_fixed S hF t (hv i))

private theorem fieldJoin_generator_low (hF : x.F = S.fock c.hbar)
    (hLow : ∀ r u, u ∈ orderedLow S r → A u ∈ orderedLow S (r+1)) (hVac : A S.vac = 0)
    {r : ℕ} {v : Fin n → x.H.E} (hv : ∀ i, v i ∈ orderedLow S r)
    (l : List (Fin n)) (t : ℝ) :
    A (fieldProductList S (r+1) (fun i => fieldFlight x t (v i)) l) ∈
      orderedLow S ((r+1)*l.length) := by
  let w (i : Fin n) := fieldFlight x t (v i)
  have hw (i) : w i ∈ orderedLow S r := fieldFlight_low S hF t (hv i)
  have he : fieldProductList S (r+1) w l = fieldProductList S r w l := by
    apply eqByTotal (config_total S)
    intro z
    rw [fieldProductList_pair S (r+1) w (fun i => orderedLow_mono S (Nat.le_succ r) (hw i)),
      fieldProductList_pair S r w hw]
  change A (fieldProductList S (r+1) w l) ∈ _
  rw [he]
  by_cases h : l = []
  · subst l
    rw [fieldProductList, hVac]
    exact Submodule.zero_mem _
  · have hpos := List.length_pos_of_ne_nil h
    exact orderedLow_mono S (by rw [Nat.succ_mul]; omega)
      (hLow _ _ (fieldProductList_low S r w l))

private theorem fieldMultiply_tendsto_left (r s : ℕ)
    {u v : ℝ → x.H.E} (hu : Tendsto u (cocompact ℝ) (𝓝 0))
    (hv : ∃ C : ℝ, ∀ t, ‖v t‖ ≤ C) :
    Tendsto (fun t => fieldMultiply S r s (u t) (v t)) (cocompact ℝ) (𝓝 0) := by
  obtain ⟨C,hC⟩ := hv
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t =>
    (fieldMultiply_bound _ _ _ _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hC t) (norm_nonneg _)) (by positivity))) ?_
  simpa only [norm_zero, zero_mul, mul_zero] using
    (hu.norm.mul_const C).const_mul ((4 : ℝ)^(r+s))

private theorem fieldJoin_deriv_list (hF : x.F = S.fock c.hbar)
    (h : FieldJoinRule x S D A) (hEL : E ≤ L) (hD : E+L ≤ D)
    (hA : ∀ u, boundedEnergy x E u → boundedEnergy x L (A u))
    (hLow : ∀ r u, u ∈ orderedLow S r → A u ∈ orderedLow S (r+1)) (hVac : A S.vac = 0)
    (hFlight : ∀ t u, A (fieldFlight x t u) = fieldFlight x t (A u))
    {d : ℝ} (hd : 0 ≤ d) (hdE : d ≤ E) (hn : (n : ℝ)*d ≤ E)
    {r : ℕ} {v : Fin n → x.H.E} (hv : ∀ i, v i ∈ orderedLow S r)
    (he : ∀ i, boundedEnergy x d (v i)) (l : List (Fin n)) (hl : l.length ≤ n) :
    let w (t : ℝ) (i : Fin n) := fieldFlight x t (v i)
    let z (t : ℝ) (i : Fin n) := fieldFlight x t (Complex.I • A (v i))
    Tendsto (fun t => fieldTangentList S (r+1) (w t) (z t) l -
      Complex.I • A (fieldProductList S (r+1) (w t) l)) (cocompact ℝ) (𝓝 0) := by
  intro w z
  have hv' i := orderedLow_mono S (Nat.le_succ r) (hv i)
  have hE (m : List (Fin n)) (hm : m.length ≤ n) (t : ℝ) :
      boundedEnergy x E (fieldProductList S (r+1) (w t) m) :=
    boundedEnergy_mono ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hd).trans hn)
      (fieldJoin_flightEnergy hF (r+1) he m t)
  induction l with
  | nil => simpa only [fieldTangentList, fieldProductList, hVac, smul_zero, sub_zero]
      using (tendsto_const_nhds (x := (0 : x.H.E)) (f := cocompact ℝ))
  | cons i l ih =>
    let p := (r+1) * l.length
    let a (t : ℝ) := fieldProductList S (r+1) (w t) l
    let b (t : ℝ) := w t i
    have hb : FieldFlightProduct x S (r+1) b := .flight (v i) (hv' i)
    have hlen : l.length ≤ n := (Nat.le_succ _).trans hl
    have hr := fieldJoin_norm_rule hF h (hd.trans hdE) hEL hD hA
      (fieldJoin_flightProduct hF hv' l) hb (hE l hlen)
      (fun t => boundedEnergy_mono hdE (fieldFlight_energy_fixed S hF t (he i)))
      (hE (i :: l) hl) (fieldJoin_generator_low hF hLow hVac hv l)
      (fun t => hLow _ _ (fieldFlight_low S hF t (hv i)))
    have h₁ := fieldMultiply_tendsto_left (S := S) p (r+1) (ih hlen) hb.bounded
    have h₂ := h₁.sub (hr.const_smul Complex.I)
    rw [smul_zero, sub_zero] at h₂
    refine h₂.congr fun t => ?_
    have hz : z t i = Complex.I • A (b t) := by simp only [z, b, w, map_smul, hFlight]
    simp only [fieldTangentList, fieldProductList, hz, map_sub, sub_apply,
      map_smul, smul_apply, smul_sub]
    change fieldMultiply S p (r+1) (fieldTangentList S (r+1) (w t) (z t) l) (b t) -
      Complex.I • fieldMultiply S p (r+1) (A (a t)) (b t) -
      (Complex.I • A (fieldMultiply S p (r+1) (a t) (b t)) -
        Complex.I • fieldMultiply S p (r+1) (A (a t)) (b t) -
        Complex.I • fieldMultiply S p (r+1) (a t) (A (b t))) =
      fieldMultiply S p (r+1) (fieldTangentList S (r+1) (w t) (z t) l) (b t) +
        Complex.I • fieldMultiply S p (r+1) (a t) (A (b t)) -
        Complex.I • A (fieldMultiply S p (r+1) (a t) (b t))
    abel

/-- A window containing the entire tuple, with room for one energy
step and all spectators, obeys the differentiated product rule. -/
theorem FieldJoinRule.derivation (h : FieldJoinRule x S D A) (hF : x.F = S.fock c.hbar)
    (hEL : E ≤ L) (hD : E+L ≤ D)
    (hA : ∀ u, boundedEnergy x E u → boundedEnergy x L (A u))
    (hLow : ∀ r u, u ∈ orderedLow S r → A u ∈ orderedLow S (r+1)) (hVac : A S.vac = 0)
    (hFlight : ∀ t u, A (fieldFlight x t u) = fieldFlight x t (A u))
    {d : ℝ} (hd : 0 ≤ d) (hdE : d ≤ E) (hn : (n : ℝ)*d ≤ E) :
    FieldDerivation (x := x) S n d A := by
  intro r v hv he
  exact fieldJoin_deriv_list hF h hEL hD hA hLow hVac hFlight hd hdE hn hv he
    ((Finset.univ : Finset (Fin n)).sort (· ≤ ·)) (by simp)

end QG.Scalar.Scattering
