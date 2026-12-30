import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCoherentCoordinates
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinedPlateau

/-! The short-delay comparison for the actual travelling merge on its
Lebesgue age line. The inputs are the two rejected intensities on the
same entangled section at each shifted date. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Scalar.Microscopic
open QG.Scalar.Binding.PressureHardExterior
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Evaporation.ClockJoinReachedBudget

open ClockJoinOneParticle ClockJoinCoherentCoordinates
open private physicalOutputCoordinates from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinCoherentCoordinates
open private diag_mono diag_smul tensorGenerator_nonneg from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinTensorComparison
open private tensorGenerator_mono crossSquare old new from QG.Scalar.BlackHoles.Evaporation.Clock.ClockJoinOneParticle

variable {c : Constants} (x : Realized c) (h : QG.ScalarModel.Null.Harmonics) (s : IdleLaw.Setting)

local notation "J" => openingWaveCombine x h s

/-- The square of the rejected one-body amplitude, summed over all
occupied legs in this count of the original complete input. -/
def rejectedIntensity (a b : ℝ) (v : (J).total.E) (n : ℕ) : ℝ :=
  let w := physicalInputCoordinates x h s v n
  (⟪w, tensorGenerator physicalModel
    (rejection (openingCut c s a) + rejection (openingCut c s b)) n w⟫_ℂ).re

private theorem row_merge_le (a b : ℝ) (v : (J).total.E) (n : ℕ) :
    ‖physicalOutputCoordinates x ((J).mix a v - (J).mix b v) n‖ ^ 2 ≤
      (4 * (n : ℝ)) * rejectedIntensity x h s a b v n := by
  rw [map_sub]
  change ‖physicalOutputCoordinates x ((J).mix a v) n -
    physicalOutputCoordinates x ((J).mix b v) n‖ ^ 2 ≤ _
  rw [physical_coordinate_merge x h s, physical_coordinate_merge x h s]
  refine (ClockJoinTensorComparison.tensorPower_difference_sq_le physicalModel
    (norm_mergeOp_le_one (openingCut_project c s a))
    (norm_mergeOp_le_one (openingCut_project c s b)) _).trans ?_
  have hle := tensorGenerator_mono physicalModel
    (mergeOp_difference_le (openingCut c s a) (openingCut c s b)) n
  rw [tensorGenerator_real_smul] at hle
  have hh := diag_mono hle (physicalInputCoordinates x h s v n)
  rw [smul_apply, diag_smul] at hh
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg n)).trans_eq (by
    simp only [rejectedIntensity]; ring)

/-- Sum the original squared merge error over the full count spectrum. -/
theorem merge_sq_le (a b : ℝ) (v : (J).total.E)
    (hSum : Summable (fun n : ℕ => (4 * (n : ℝ)) * rejectedIntensity x h s a b v n)) :
    ‖(J).mix a v - (J).mix b v‖ ^ 2 ≤
      ∑' n : ℕ, (4 * (n : ℝ)) * rejectedIntensity x h s a b v n := by
  let w := physicalOutputCoordinates x ((J).mix a v - (J).mix b v)
  rw [← (physicalOutputCoordinates x).norm_map]
  have hn : ‖w‖ ^ 2 = ∑' n, ‖w n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) w
  rw [hn]
  apply Summable.tsum_le_tsum (fun n => row_merge_le x h s a b v n) _ hSum
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp w).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

private theorem rejection_nonneg {U : Hilbert} (P : Op U) : 0 ≤ rejection P := by
  unfold rejection crossSquare
  exact add_nonneg
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (((1 - P).comp old).isPositive_adjoint_comp_self))
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr ((P.comp new).isPositive_adjoint_comp_self))

private theorem intensity_nonneg (a b : ℝ) (v : (J).total.E) (n : ℕ) :
    0 ≤ rejectedIntensity x h s a b v n := by
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (tensorGenerator_nonneg physicalModel
    (add_nonneg (rejection_nonneg _) (rejection_nonneg _)) n)).re_inner_nonneg_right _

/-- On the retained count window, only the total rejected intensity
is needed. The count price is linear in the actual ceiling. -/
theorem merge_sq_le_of_count_cap (a b : ℝ) (v : (J).total.E) (N : ℕ)
    (hN : ∀ n, N < n → physicalInputCoordinates x h s v n = 0) :
    ‖(J).mix a v - (J).mix b v‖ ^ 2 ≤
      (4 * (N : ℝ)) * ∑ n ∈ Finset.range (N + 1), rejectedIntensity x h s a b v n := by
  have hTail (n : ℕ) (hn : n ∉ Finset.range (N + 1)) :
      (4 * (n : ℝ)) * rejectedIntensity x h s a b v n = 0 := by
    have hn' : N < n := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn
    simp [rejectedIntensity, hN n hn']
  have hs : Summable (fun n : ℕ => (4 * (n : ℝ)) * rejectedIntensity x h s a b v n) :=
    (hasSum_sum_of_ne_finset_zero hTail).summable
  refine (merge_sq_le x h s a b v hs).trans ?_
  rw [tsum_eq_sum hTail, Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn' : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn') (by norm_num)) (intensity_nonneg x h s a b v n)

open private lifted_action from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedContinuationL2
open private shiftDifference_bound from QG.Scalar.BlackHoles.Evaporation.Clock.ClockTaperedJoin

/-- The measured short delay pays the integrated rejected intensity on
the same shifted section. The resulting bound is the input used by
the smooth packing convolution. -/
theorem shiftDifference_sq_le (u : Lp (J).total.E 2 (volume : Measure ℝ)) (δ : ℝ)
    {B : ℝ → ℝ} (hB : Integrable B)
    (hI : ∀ᵐ t ∂volume,
      let a := t - opens s - δ
      let b := t - opens s
      let v := u (t - δ)
      Summable (fun n : ℕ => (4 * (n : ℝ)) * rejectedIntensity x h s a b v n) ∧
        (∑' n : ℕ, (4 * (n : ℝ)) * rejectedIntensity x h s a b v n) ≤ B t) :
    (∫ t, ‖ClockTaperedJoin.shiftDifference x h s u (t,δ)‖ ^ 2) ≤ ∫ t, B t := by
  have hU := ((Lp.memLp u).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).comp_sub_right δ
  have hUS : AEStronglyMeasurable (fun t : ℝ => u (t - δ)) volume :=
    ((Lp.stronglyMeasurable u).comp_measurable (measurable_id.sub measurable_const)).aestronglyMeasurable
  have hM (d : ℝ) : AEStronglyMeasurable
      (fun t : ℝ => (J).mix (t - opens s - d) (u (t - δ))) volume := by
    exact lifted_action (T := fun v b => (J).mix b v)
      (fun _ => ContinuousLinearMap.continuous _)
      (fun v => (PhysicalOpeningContinuation.join_continuous x h s v).stronglyMeasurable)
      ((measurable_id.sub measurable_const).sub measurable_const) hUS
  have hM' : AEStronglyMeasurable
      (fun t : ℝ => ClockTaperedJoin.shiftDifference x h s u (t,δ)) volume := by
    simpa only [ClockTaperedJoin.shiftDifference, sub_zero, Pi.sub_def] using (hM δ).sub (hM 0)
  have hInt : Integrable (fun t : ℝ => ‖ClockTaperedJoin.shiftDifference x h s u (t,δ)‖ ^ 2) := by
    refine (hU.const_mul (4 : ℝ)).mono'
      (hM'.norm.pow 2) (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg _) (shiftDifference_bound x h s u (t,δ)) 2).trans_eq (by ring)
  refine integral_mono_ae hInt hB ?_
  filter_upwards [hI] with t ht
  exact (merge_sq_le x h s (t - opens s - δ) (t - opens s) (u (t - δ)) ht.1).trans ht.2

end QG.Scalar.Evaporation.ClockJoinReachedBudget
