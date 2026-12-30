import QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingMomentumBump

/-! The copy-false three-scalar marker on its total-momentum fibres. -/

noncomputable section

open MeasureTheory Set Filter QG.ScalarModel QG.ScalarModel.BH
open scoped ContDiff

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 800000

open QG.Scalar.Binding.PressureFillingMomentumBump
open private triangle triangle_norm triangle_sum from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets

abbrev MarkerRelative := Space3 × Space3

/-- All momenta here are dimensionless; the third leg is fixed by the
total momentum. The two independent legs carry product Lebesgue measure. -/
def oneDateMarkerProduct (a : ℝ) (q : Space3) (v : MarkerRelative) : ℝ :=
  Body.marker a false ‖v.1‖ * Body.marker a false ‖v.2‖ *
    Body.marker a false ‖q - (v.1 + v.2)‖

def oneDateMarkerMass (a : ℝ) (q : Space3) : ℝ :=
  ∫ v, oneDateMarkerProduct a q v ^ 2

def oneDateMarkerRelative (a : ℝ) (q : Space3) (v : MarkerRelative) : ℝ :=
  oneDateMarkerProduct a q v / Real.sqrt (oneDateMarkerMass a q)

private def markerWidth (a : ℝ) : ℝ := (20 * a ^ (3 / 4 : ℝ))⁻¹

private theorem markerWidth_pos {a : ℝ} (ha : 0 < a) : 0 < markerWidth a := by
  unfold markerWidth
  positivity

private theorem markerContinuous (a : ℝ) : Continuous (Body.marker a false) := by
  unfold Body.marker
  have hBump : baseBump = fun u => expNegInvGlue (1 - u ^ 2) := by
    funext u
    have hu : |u| < 1 ↔ 0 < 1 - u ^ 2 := by
      calc
        |u| < 1 ↔ |u| ^ 2 < (1 : ℝ) ^ 2 := (sq_lt_sq₀ (abs_nonneg u) zero_le_one).symm
        _ ↔ 0 < 1 - u ^ 2 := by rw [sq_abs, one_pow, sub_pos]
    by_cases hu' : |u| < 1
    · simp [baseBump, hu', expNegInvGlue, (hu.mp hu').not_ge]
    · simp [baseBump, hu', expNegInvGlue, le_of_not_gt (mt hu.mpr hu')]
  rw [hBump]
  simp only [Bool.false_eq_true, ite_false, sub_zero]
  exact (expNegInvGlue.contDiff : ContDiff ℝ ∞ expNegInvGlue).continuous.comp (by fun_prop)

private theorem marker_pos {a h : ℝ} (ha : 0 < a) (hh : |h - a ^ (-1 / 2 : ℝ)| < markerWidth a) :
    0 < Body.marker a false h := by
  let D := 20 * a ^ (3 / 4 : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have harg : |D * (h - a ^ (-1 / 2 : ℝ))| < 1 := by
    rw [abs_mul, abs_of_pos hD, ← lt_div_iff₀' hD, one_div]
    exact hh
  change |20 * a ^ (3 / 4 : ℝ) * (h - a ^ (-1 / 2 : ℝ))| < 1 at harg
  simp only [Body.marker, Bool.false_eq_true, ite_false, sub_zero, baseBump, harg, ite_true, Real.exp_pos]

private theorem marker_zero {a h : ℝ} (ha : 0 < a)
    (hh : a ^ (-1 / 2 : ℝ) + markerWidth a ≤ h) : Body.marker a false h = 0 := by
  let D := 20 * a ^ (3 / 4 : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hw : 0 < markerWidth a := markerWidth_pos ha
  have harg : 1 ≤ |D * (h - a ^ (-1 / 2 : ℝ))| := by
    rw [abs_mul, abs_of_pos hD, abs_of_nonneg (by linarith), ← div_le_iff₀' hD, one_div]
    change markerWidth a ≤ h - a ^ (-1 / 2 : ℝ)
    linarith
  change 1 ≤ |20 * a ^ (3 / 4 : ℝ) * (h - a ^ (-1 / 2 : ℝ))| at harg
  simp only [Body.marker, Bool.false_eq_true, ite_false, sub_zero, baseBump, not_lt.mpr harg]

private theorem markerProductContinuous (a : ℝ) :
    Continuous (fun z : Space3 × MarkerRelative => oneDateMarkerProduct a z.1 z.2) := by
  unfold oneDateMarkerProduct
  have h := markerContinuous a
  exact ((h.comp (by fun_prop)).mul (h.comp (by fun_prop))).mul (h.comp (by fun_prop))

private theorem markerProductContinuous_fixed (a : ℝ) (q : Space3) :
    Continuous (oneDateMarkerProduct a q) := by
  unfold oneDateMarkerProduct
  have h := markerContinuous a
  exact ((h.comp (by fun_prop)).mul (h.comp (by fun_prop))).mul (h.comp (by fun_prop))

private theorem markerProductCompact {a : ℝ} (ha : 0 < a) (q : Space3) :
    HasCompactSupport (oneDateMarkerProduct a q) := by
  let B := a ^ (-1 / 2 : ℝ) + markerWidth a
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : Space3) B).prod (isCompact_closedBall (0 : Space3) B))
  intro v hv
  have h₁ : ‖v.1‖ ≤ B := by
    by_contra! he
    exact hv (by simp [oneDateMarkerProduct, marker_zero ha he.le])
  have h₂ : ‖v.2‖ ≤ B := by
    by_contra! he
    exact hv (by simp [oneDateMarkerProduct, marker_zero ha he.le])
  exact ⟨by simpa using h₁, by simpa using h₂⟩

private theorem markerProductSq_integrable {a : ℝ} (ha : 0 < a) (q : Space3) :
    Integrable (fun v => oneDateMarkerProduct a q v ^ 2) := by
  have hC : HasCompactSupport (fun v => oneDateMarkerProduct a q v ^ 2) := by
    rw [show (fun v => oneDateMarkerProduct a q v ^ 2) =
      oneDateMarkerProduct a q * oneDateMarkerProduct a q from funext fun _ => pow_two _]
    exact (markerProductCompact ha q).mul_right
  exact ((markerProductContinuous_fixed a q).pow 2).integrable_of_hasCompactSupport hC

private theorem markerMass_pos {a : ℝ} (ha : 0 < a) {q : Space3} (hq : ‖q‖ < markerWidth a) :
    0 < oneDateMarkerMass a q := by
  let r := a ^ (-1 / 2 : ℝ)
  have hr : 0 < r := Real.rpow_pos_of_pos ha _
  let k (i : Fin 3) := r • triangle i
  have hk (i : Fin 3) : ‖k i‖ = r := by
    simp [k, norm_smul, Real.norm_of_nonneg hr.le, triangle_norm]
  have hs : k 0 + k 1 + k 2 = 0 := by
    simpa only [Fin.sum_univ_three] using
      (show ∑ i, k i = 0 by simp [k, ← Finset.smul_sum, triangle_sum])
  have hLeg : 0 < Body.marker a false r := marker_pos ha (by
    change |r-r| < markerWidth a
    simpa using markerWidth_pos ha)
  have hThird : q - (k 0 + k 1) = q + k 2 := by
    rw [sub_eq_add_neg, neg_eq_of_add_eq_zero_right hs]
  have hNear : |‖q + k 2‖ - r| < markerWidth a := by
    have h := abs_norm_sub_norm_le (q + k 2) (k 2)
    rw [add_sub_cancel_right, hk 2] at h
    exact h.trans_lt hq
  have hPoint : 0 < oneDateMarkerProduct a q (k 0, k 1) := by
    rw [oneDateMarkerProduct, hk 0, hk 1, hThird]
    exact mul_pos (mul_pos hLeg hLeg) (marker_pos ha hNear)
  exact integral_pos_of_integrable_nonneg_nonzero (x := (k 0, k 1))
    ((markerProductContinuous_fixed a q).pow 2)
    (markerProductSq_integrable ha q) (fun v => sq_nonneg (oneDateMarkerProduct a q v))
    (pow_ne_zero _ hPoint.ne')

/-- The actual copy-false product has strictly positive squared mass
throughout the open total-momentum ball of one marker half-width. Its
fibre normalization has exactly unit mass in the two relative momenta. -/
theorem oneDateMarkerRelative_unit {a : ℝ} (ha : 0 < a) {q : Space3}
    (hq : ‖q‖ < (20 * a ^ (3 / 4 : ℝ))⁻¹) :
    Integrable (fun v => oneDateMarkerRelative a q v ^ 2) ∧
      (∫ v, oneDateMarkerRelative a q v ^ 2) = 1 := by
  have hm := markerMass_pos ha hq
  refine ⟨?_, ?_⟩
  · simpa only [oneDateMarkerRelative, div_pow] using
      (markerProductSq_integrable ha q).div_const ((Real.sqrt (oneDateMarkerMass a q)) ^ 2)
  · simp only [oneDateMarkerRelative, div_pow, integral_div, Real.sq_sqrt hm.le]
    change oneDateMarkerMass a q / oneDateMarkerMass a q = 1
    exact div_self hm.ne'

private theorem markerRelativeMeasurable (a : ℝ) :
    Measurable (fun z : Space3 × MarkerRelative => oneDateMarkerRelative a z.1 z.2) := by
  have hm : Measurable (oneDateMarkerMass a) := by
    exact ((markerProductContinuous a).pow 2).stronglyMeasurable.integral_prod_right'.measurable
  exact (markerProductContinuous a).measurable.div (Real.continuous_sqrt.measurable.comp
    (hm.comp measurable_fst))

private def markerShear : Space3 × MarkerRelative ≃ᵐ Space3 × MarkerRelative where
  toFun z := (z.1 + (z.2.1 + z.2.2), z.2)
  invFun z := (z.1 - (z.2.1 + z.2.2), z.2)
  left_inv z := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv z := Prod.ext (sub_add_cancel _ _) rfl
  measurable_toFun := by
    change Measurable (fun z : Space3 × MarkerRelative => (z.1 + (z.2.1 + z.2.2), z.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : Space3 × MarkerRelative => (z.1 - (z.2.1 + z.2.2), z.2))
    fun_prop

def oneDateMarkerChart : Shell 3 ≃ᵐ Space3 × MarkerRelative :=
  (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Space3) (Fin.last 2)).trans
    ((MeasurableEquiv.refl Space3).prodCongr MeasurableEquiv.finTwoArrow))).trans markerShear

theorem oneDateMarkerChart_apply (k : Shell 3) :
    oneDateMarkerChart k = (∑ i, k i, (k 0, k 1)) := by
  change (k 2 + (k 0 + k 1), (k 0, k 1)) = (∑ i, k i, (k 0, k 1))
  simp only [Fin.sum_univ_three, add_comm (k 2)]

theorem oneDateMarkerChart_preserving : MeasurePreserving oneDateMarkerChart := by
  have hShear : MeasurePreserving markerShear := by
    have h := (MeasurePreserving.id (volume : Measure MarkerRelative)).skew_product
      (g := fun z : MarkerRelative => fun q : Space3 => q + (z.1 + z.2)) (by fun_prop)
      (Eventually.of_forall fun z => (measurePreserving_add_right volume (z.1 + z.2)).map_eq)
    exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)
  exact hShear.comp (((MeasurePreserving.id (volume : Measure Space3)).prod
    (volume_preserving_finTwoArrow Space3)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => Space3) (Fin.last 2)))

/-- The total-momentum envelope multiplies the unit relative wave before
transport back to the three original momentum coordinates. -/
def oneDateMarkerWave (a : ℝ) (η : Space3 → ℝ) (k : Shell 3) : ℝ :=
  let z := oneDateMarkerChart k
  η z.1 * oneDateMarkerRelative a z.1 z.2

theorem oneDateMarkerWave_formula (a : ℝ) (η : Space3 → ℝ) (k : Shell 3) :
    oneDateMarkerWave a η k = η (∑ i, k i) *
      (∏ i, Body.marker a false ‖k i‖) / Real.sqrt (oneDateMarkerMass a (∑ i, k i)) := by
  unfold oneDateMarkerWave
  rw [oneDateMarkerChart_apply]
  simp only [oneDateMarkerRelative, oneDateMarkerProduct, Fin.prod_univ_three, Fin.sum_univ_three]
  rw [add_sub_cancel_left]
  ring

/-- The norm is exactly the norm of the chosen total-momentum envelope
in Lebesgue measure. The envelope may correlate all three physical legs. -/
theorem oneDateMarkerWave_normSq {a : ℝ} (ha : 0 < a) {η : Space3 → ℝ}
    (hη : Measurable η) (hSq : Integrable (fun q => η q ^ 2))
    (hSupp : ∀ q, η q ≠ 0 → ‖q‖ < (20 * a ^ (3 / 4 : ℝ))⁻¹) :
    Integrable (fun k => oneDateMarkerWave a η k ^ 2) ∧
      (∫ k, oneDateMarkerWave a η k ^ 2) = ∫ q, η q ^ 2 := by
  let f (z : Space3 × MarkerRelative) := (η z.1 * oneDateMarkerRelative a z.1 z.2) ^ 2
  have hM : Measurable f := ((hη.comp measurable_fst).mul (markerRelativeMeasurable a)).pow_const _
  have hfib (q : Space3) :
      Integrable (fun v => f (q, v)) ∧ (∫ v, f (q, v)) = η q ^ 2 := by
    by_cases hq : η q = 0
    · simp [f, hq]
    · obtain ⟨hi, hI⟩ := oneDateMarkerRelative_unit ha (hSupp q hq)
      refine ⟨by simpa only [f, mul_pow] using hi.const_mul (η q ^ 2), ?_⟩
      simp only [f, mul_pow, integral_const_mul, hI, mul_one]
  have hInt : Integrable f ((volume : Measure Space3).prod (volume : Measure MarkerRelative)) := by
    refine (integrable_prod_iff hM.aestronglyMeasurable).2
      ⟨Eventually.of_forall fun q => (hfib q).1, ?_⟩
    have hEq (q : Space3) : (∫ v, ‖f (q, v)‖) = η q ^ 2 := by
      refine (integral_congr_ae (.of_forall fun v => ?_)).trans (hfib q).2
      exact Real.norm_of_nonneg (sq_nonneg _)
    simpa only [hEq] using hSq
  refine ⟨(oneDateMarkerChart_preserving.integrable_comp_emb
    oneDateMarkerChart.measurableEmbedding).2 hInt, ?_⟩
  change (∫ k, f (oneDateMarkerChart k)) = _
  rw [oneDateMarkerChart_preserving.integral_comp oneDateMarkerChart.measurableEmbedding]
  exact (integral_prod _ hInt).trans
    (integral_congr_ae (Eventually.of_forall fun q => (hfib q).2))

theorem oneDateMarkerMass_rotation (a : ℝ) (R : Space3 ≃ₗᵢ[ℝ] Space3) (q : Space3) :
    oneDateMarkerMass a (R q) = oneDateMarkerMass a q := by
  let E := R.toHomeomorph.toMeasurableEquiv.prodCongr R.toHomeomorph.toMeasurableEquiv
  have hE : MeasurePreserving E := R.measurePreserving.prod R.measurePreserving
  unfold oneDateMarkerMass
  rw [← hE.integral_comp E.measurableEmbedding]
  apply integral_congr_ae
  exact Eventually.of_forall fun v => by
    change oneDateMarkerProduct a (R q) (R v.1, R v.2) ^ 2 = _
    simp only [oneDateMarkerProduct, ← map_add, ← map_sub, LinearIsometryEquiv.norm_map]

theorem oneDateMarkerWave_perm (a : ℝ) (η : Space3 → ℝ)
    (k : Shell 3) (π : Equiv.Perm (Fin 3)) :
    oneDateMarkerWave a η (k ∘ π) = oneDateMarkerWave a η k := by
  simp only [oneDateMarkerWave_formula, Function.comp_apply]
  rw [Equiv.sum_comp π k, Equiv.prod_comp π (fun i => Body.marker a false ‖k i‖)]

theorem oneDateMarkerWave_rotation (a : ℝ) (η : Space3 → ℝ)
    (hRadial : ∀ q q', ‖q‖ = ‖q'‖ → η q = η q')
    (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Shell 3) :
    oneDateMarkerWave a η (R ∘ k) = oneDateMarkerWave a η k := by
  simp only [oneDateMarkerWave_formula, Function.comp_apply, LinearIsometryEquiv.norm_map,
    ← map_sum, oneDateMarkerMass_rotation, hRadial _ _ (R.norm_map _)]

/-- A smooth radial bump of prescribed total-momentum support, normalized
in the same Lebesgue measure as the three-leg wave. -/
def oneDateMarkerEnvelope (ρ : ℝ) (q : Space3) : ℝ :=
  momentumBump ρ q / Real.sqrt (∫ p, momentumBump ρ p ^ 2)

private theorem markerEnvelope_unit {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (fun q => oneDateMarkerEnvelope ρ q ^ 2) ∧
      (∫ q, oneDateMarkerEnvelope ρ q ^ 2) = 1 := by
  have hC : HasCompactSupport (fun q => momentumBump ρ q ^ 2) := by
    rw [show (fun q => momentumBump ρ q ^ 2) = momentumBump ρ * momentumBump ρ from
      funext fun _ => pow_two _]
    exact (momentumBump_hasCompactSupport hρ).mul_right
  have hm : Integrable (fun q => momentumBump ρ q ^ 2) :=
    ((momentumBump_smooth ρ).continuous.pow 2).integrable_of_hasCompactSupport hC
  have hp : 0 < ∫ q, momentumBump ρ q ^ 2 :=
    integral_pos_of_integrable_nonneg_nonzero ((momentumBump_smooth ρ).continuous.pow 2) hm
      (fun _ => sq_nonneg _) (pow_ne_zero _ ((momentumBump_pos_iff hρ 0).2 (by simpa)).ne')
  refine ⟨?_, ?_⟩
  · simpa only [oneDateMarkerEnvelope, div_pow] using
      hm.div_const (Real.sqrt (∫ q, momentumBump ρ q ^ 2) ^ 2)
  · simp only [oneDateMarkerEnvelope, div_pow, integral_div, Real.sq_sqrt hp.le, div_self hp.ne']

/-- The normalized correlated marker is symmetric in its three scalar
slots, radial under common rotation, and supported at total momenta
in the prescribed open ball. The radius is below the canonical marker
half-width. Its squared integral is one in the original momenta. -/
theorem oneDateMarkerWave_unit {a ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hWidth : ρ ≤ (20 * a ^ (3 / 4 : ℝ))⁻¹) :
    Integrable (fun k => oneDateMarkerWave a (oneDateMarkerEnvelope ρ) k ^ 2) ∧
      (∫ k, oneDateMarkerWave a (oneDateMarkerEnvelope ρ) k ^ 2) = 1 ∧
      (∀ k, oneDateMarkerWave a (oneDateMarkerEnvelope ρ) k ≠ 0 → ‖∑ i, k i‖ < ρ) ∧
      (∀ k (π : Equiv.Perm (Fin 3)), oneDateMarkerWave a (oneDateMarkerEnvelope ρ) (k ∘ π) =
        oneDateMarkerWave a (oneDateMarkerEnvelope ρ) k) ∧
      (∀ k (R : Space3 ≃ₗᵢ[ℝ] Space3), oneDateMarkerWave a (oneDateMarkerEnvelope ρ) (R ∘ k) =
        oneDateMarkerWave a (oneDateMarkerEnvelope ρ) k) := by
  have hM : Measurable (oneDateMarkerEnvelope ρ) :=
    (momentumBump_smooth ρ).continuous.measurable.div_const _
  have hSupp (q : Space3) (hq : oneDateMarkerEnvelope ρ q ≠ 0) : ‖q‖ < ρ := by
    have hb : momentumBump ρ q ≠ 0 := fun he => hq (by simp [oneDateMarkerEnvelope, he])
    exact (momentumBump_pos_iff hρ q).mp
      (lt_of_le_of_ne (momentumBump_nonneg ρ q) hb.symm)
  obtain ⟨hi, hu⟩ := markerEnvelope_unit hρ
  obtain ⟨hInt, hEq⟩ := oneDateMarkerWave_normSq ha hM hi fun q hq => (hSupp q hq).trans_le hWidth
  refine ⟨hInt, hEq.trans hu, ?_, oneDateMarkerWave_perm a _, ?_⟩
  · intro k hk
    apply hSupp
    intro he
    exact hk (by simp only [oneDateMarkerWave_formula, he, zero_mul, zero_div])
  · intro k R
    exact oneDateMarkerWave_rotation a _ (fun q q' hqq' => by
      rw [oneDateMarkerEnvelope, oneDateMarkerEnvelope, momentumBump_radial ρ hqq']) R k

end QG.Scalar.Laboratory
