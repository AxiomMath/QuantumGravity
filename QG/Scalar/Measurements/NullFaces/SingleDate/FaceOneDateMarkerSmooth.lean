import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCorrelatedMarker
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! Fixed-scale smoothness of the physical marker. Its fibre mass is a
triple convolution of the squared annular profile. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped ContDiff Convolution Topology SchwartzMap

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.PressureFillingMomentumBump
open private markerWidth markerWidth_pos marker_zero markerMass_pos markerProductSq_integrable
  from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateCorrelatedMarker

private theorem baseBump_glue : baseBump = fun t => expNegInvGlue (1 - t ^ 2) := by
  funext t
  have h : |t| < 1 ↔ 0 < 1 - t ^ 2 := by
    calc
      |t| < 1 ↔ |t| ^ 2 < (1 : ℝ) ^ 2 := (sq_lt_sq₀ (abs_nonneg t) zero_le_one).symm
      _ ↔ 0 < 1 - t ^ 2 := by rw [sq_abs, one_pow, sub_pos]
  by_cases ht : |t| < 1
  · simp [baseBump, ht, expNegInvGlue, (h.mp ht).not_ge]
  · simp [baseBump, ht, expNegInvGlue, le_of_not_gt (mt h.mpr ht)]

private theorem baseBump_contDiff : ContDiff ℝ ∞ baseBump := by
  rw [baseBump_glue]
  exact expNegInvGlue.contDiff.comp (by fun_prop)

private theorem markerWidth_lt_radius {a : ℝ} (ha : 1 ≤ a) :
    markerWidth a < a ^ (-1 / 2 : ℝ) := by
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have h : 0 < a ^ (-(3 / 4) : ℝ) := Real.rpow_pos_of_pos ha' _
  rw [markerWidth, mul_inv_rev, ← Real.rpow_neg ha'.le]
  exact (show a ^ (-(3 / 4) : ℝ) * (20 : ℝ)⁻¹ < a ^ (-(3 / 4) : ℝ) by linarith).trans_le
    (Real.rpow_le_rpow_of_exponent_le ha (by norm_num))

private theorem marker_zero_inner {a h : ℝ} (ha : 0 < a)
    (hh : h ≤ a ^ (-1 / 2 : ℝ) - markerWidth a) : Body.marker a false h = 0 := by
  let D := 20 * a ^ (3 / 4 : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hNeg : h - a ^ (-1 / 2 : ℝ) ≤ 0 := by linarith [markerWidth_pos ha]
  have harg : 1 ≤ |D * (h - a ^ (-1 / 2 : ℝ))| := by
    rw [abs_mul, abs_of_pos hD, abs_of_nonpos hNeg, ← div_le_iff₀' hD, one_div]
    change markerWidth a ≤ -(h - a ^ (-1 / 2 : ℝ))
    linarith
  change 1 ≤ |20 * a ^ (3 / 4 : ℝ) * (h - a ^ (-1 / 2 : ℝ))| at harg
  simp only [Body.marker, Bool.false_eq_true, ite_false, sub_zero, baseBump, not_lt.mpr harg]

private theorem markerRadial_smooth {a : ℝ} (ha : 1 ≤ a) :
    ContDiff ℝ ∞ (fun k : Space3 => Body.marker a false ‖k‖) := by
  rw [contDiff_iff_contDiffAt]
  intro k
  by_cases hk : k = 0
  · subst k
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have h := (continuous_norm.continuousAt : ContinuousAt (fun k : Space3 => ‖k‖) 0).eventually_lt
      (g := fun _ => a ^ (-1 / 2 : ℝ) - markerWidth a) continuousAt_const
      (by simp [sub_pos.mpr (markerWidth_lt_radius ha)])
    exact h.mono fun k hk => marker_zero_inner (zero_lt_one.trans_le ha) hk.le
  · unfold Body.marker
    simp only [Bool.false_eq_true, ite_false, sub_zero]
    exact baseBump_contDiff.contDiffAt.comp _
      (contDiffAt_const.mul ((contDiffAt_norm ℝ hk).sub contDiffAt_const))

private def markerSquare (a : ℝ) (k : Space3) : ℝ := Body.marker a false ‖k‖ ^ 2

private theorem markerSquare_compact {a : ℝ} (ha : 0 < a) : HasCompactSupport (markerSquare a) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Space3) (a ^ (-1 / 2 : ℝ) + markerWidth a))
  intro k hk
  by_contra! ho
  have hn : a ^ (-1 / 2 : ℝ) + markerWidth a < ‖k‖ := by simpa using ho
  exact hk (by simp [markerSquare, marker_zero ha hn.le])

/-- The normalization mass in the two relative Lebesgue variables is the
triple convolution of the original squared annular weight. -/
theorem oneDateMarkerMass_convolution {a : ℝ} (ha : 0 < a) (q : Space3) :
    oneDateMarkerMass a q = (markerSquare a ⋆ (markerSquare a ⋆ markerSquare a)) q := by
  let f := markerSquare a
  change (∫ v : Space3 × Space3, oneDateMarkerProduct a q v ^ 2
    ∂(volume : Measure Space3).prod volume) = (f ⋆ (f ⋆ f)) q
  have hi := markerProductSq_integrable ha q
  change Integrable _ ((volume : Measure Space3).prod (volume : Measure Space3)) at hi
  rw [integral_prod _ hi, convolution_lsmul]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  change (∫ v, oneDateMarkerProduct a q (u, v) ^ 2) = f u * (f ⋆ f) (q - u)
  rw [convolution_lsmul, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  simp only [oneDateMarkerProduct, f, markerSquare, smul_eq_mul, mul_pow, mul_assoc, sub_sub]

/-- The physical normalization is smooth in the total momentum on the
whole Euclidean space, including outside its positive region. -/
theorem oneDateMarkerMass_smooth {a : ℝ} (ha : 1 ≤ a) : ContDiff ℝ ∞ (oneDateMarkerMass a) := by
  let f := markerSquare a
  have hf : ContDiff ℝ ∞ f := (markerRadial_smooth ha).pow 2
  have hc := markerSquare_compact (zero_lt_one.trans_le ha)
  have hi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hc
  have hg : ContDiff ℝ ∞ (f ⋆ f) := hc.contDiff_convolution_right _ hi.locallyIntegrable hf
  rw [show oneDateMarkerMass a = f ⋆ (f ⋆ f) from funext (oneDateMarkerMass_convolution
    (zero_lt_one.trans_le ha))]
  exact (hc.convolution _ hc).contDiff_convolution_right _ hi.locallyIntegrable hg

private theorem markerEnvelope_zero {ρ : ℝ} (hρ : 0 < ρ) {q : Space3} (hq : ρ ≤ ‖q‖) :
    oneDateMarkerEnvelope ρ q = 0 := by
  have hn := momentumBump_nonneg ρ q
  have hp := momentumBump_pos_iff hρ q
  have hz : momentumBump ρ q = 0 := le_antisymm (not_lt.mp (fun h => hq.not_gt (hp.mp h))) hn
  simp [oneDateMarkerEnvelope, hz]

private theorem markerNormalizedEnvelope_smooth {a ρ : ℝ} (ha : 1 ≤ a) (hρ : 0 < ρ)
    (hwidth : ρ < markerWidth a) :
    ContDiff ℝ ∞ (fun q => oneDateMarkerEnvelope ρ q / Real.sqrt (oneDateMarkerMass a q)) := by
  rw [contDiff_iff_contDiffAt]
  intro q
  by_cases hq : ‖q‖ < markerWidth a
  · have hc : ContDiff ℝ ∞ (oneDateMarkerEnvelope ρ) := (momentumBump_smooth ρ).div_const _
    have hp := markerMass_pos (zero_lt_one.trans_le ha) hq
    exact hc.contDiffAt.div ((oneDateMarkerMass_smooth ha).contDiffAt.sqrt hp.ne')
      (Real.sqrt_pos_of_pos hp).ne'
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have he := continuousAt_const.eventually_lt
      (continuous_norm.continuousAt : ContinuousAt (fun q : Space3 => ‖q‖) q)
      (show ρ < ‖q‖ from hwidth.trans_le (le_of_not_gt hq))
    exact he.mono fun q hq => by simp [markerEnvelope_zero hρ hq.le]

/-- At each fixed scale with the total-momentum bump strictly inside the
positive-mass region, the correlated three-leg wave is smooth. -/
theorem oneDateMarkerWave_smooth {a ρ : ℝ} (ha : 1 ≤ a) (hρ : 0 < ρ)
    (hwidth : ρ < (20 * a ^ (3 / 4 : ℝ))⁻¹) :
    ContDiff ℝ ∞ (oneDateMarkerWave a (oneDateMarkerEnvelope ρ)) := by
  have hRad := markerRadial_smooth ha
  have hEnv := markerNormalizedEnvelope_smooth ha hρ hwidth
  have hEq : oneDateMarkerWave a (oneDateMarkerEnvelope ρ) = fun k =>
      (oneDateMarkerEnvelope ρ (∑ i, k i) / Real.sqrt (oneDateMarkerMass a (∑ i, k i))) *
        (∏ i, Body.marker a false ‖k i‖) := by
    funext k
    rw [oneDateMarkerWave_formula]
    ring
  rw [hEq]
  exact (hEnv.comp (by fun_prop)).mul (contDiff_prod fun i _ => hRad.comp (contDiff_apply ℝ Space3 i))

/-- The support lies in the same closed annular outer ball on each of
its three legs. The envelope only restricts this compact set further. -/
theorem oneDateMarkerWave_compact {a : ℝ} (ha : 0 < a) (η : Space3 → ℝ) :
    HasCompactSupport (oneDateMarkerWave a η) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi (fun _ : Fin 3 => isCompact_closedBall (0 : Space3)
      (a ^ (-1 / 2 : ℝ) + markerWidth a)))
  intro k hk i _
  by_contra! ho
  have hn : a ^ (-1 / 2 : ℝ) + markerWidth a < ‖k i‖ := by simpa using ho
  exact hk (by rw [oneDateMarkerWave_formula,
    Finset.prod_eq_zero (Finset.mem_univ i) (marker_zero ha hn.le), mul_zero, zero_div])

end QG.Scalar.Laboratory
