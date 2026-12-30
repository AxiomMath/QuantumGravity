import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadHalfDecay
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius
import QG.Scalar.Dynamics.Radiation.Counting.SharpScheduledStage

/-! Logarithmic decay of the colour-share stage factor after summing dyads. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open QG.Canonical.RadialDelay (Windows)
open private broad_radius_log_power from QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadRadius

set_option autoImplicit false

/-- Fixed powers of the dyadic stage length are smaller than the square
root of the log of the stage. -/
theorem broad_share_slow (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℝ in atTop, (wickVertexDyadicStageLength j)^p / Real.sqrt (Real.log j) ≤ ε := by
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually
      (broad_radius_log_power p (by norm_num : (0 : ℝ) < 1/2) hε)] with j hj hSmall
  have hLog := Real.log_pos (show 1 < j by linarith)
  have hLogLog : 0 ≤ Real.log (1 + Real.log j) :=
    Real.log_nonneg (by linarith only [hLog])
  have hLength : wickVertexDyadicStageLength j ≤ 2 + Real.log (1 + Real.log j) := by
    unfold wickVertexDyadicStageLength
    linarith
  have hLength₀ : 0 ≤ wickVertexDyadicStageLength j := by
    unfold wickVertexDyadicStageLength
    linarith only [hLogLog]
  apply (div_le_iff₀ (Real.sqrt_pos.2 hLog)).2
  rw [Real.sqrt_eq_rpow]
  exact (pow_le_pow_left₀ hLength₀ hLength p).trans hSmall

/-- Beyond the lower radius, all shell stages have the same logarithmic
gain. The two sides of the dyadic sum have a uniform total weight. -/
theorem broad_share_dyads {c : Constants} {N j₀ : ℕ} {W : Windows}
    {w : SplittingWindows N c} (hw : Scheduled W j₀ w) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ l : ℝ in atTop, ∀ I : Finset ℕ, (∀ i ∈ I, l^(98/100:ℝ) ≤ r (w.d+i)) →
      (∑ i ∈ I, let R := idealColourCutRadius w i
        (wickVertexDyadicStageLength (w.J i))^p / Real.sqrt (Real.log (w.J i)) *
          (min (l/R) (R/l))^(1/2:ℝ)) ≤ ε := by
  obtain ⟨j, hj⟩ := eventually_atTop.1 (broad_share_slow p (show 0 < ε/8 by positivity))
  have hLower : Tendsto (fun l : ℝ => (W.stage (l^(98/100:ℝ)) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (W.unbounded.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 98/100)))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hLower.eventually_ge_atTop j] with l hl hStage
  intro I hI
  let weight (i : ℕ) := Real.sqrt (min (l/idealColourCutRadius w i) (idealColourCutRadius w i/l))
  have hWeight : (∑ i ∈ I, weight i) ≤ 8 := broad_half_sum w (zero_lt_one.trans_le hl) I
  calc
    _ ≤ ∑ i ∈ I, (ε/8)*weight i := by
      apply Finset.sum_le_sum
      intro i hi
      have hiStage : (W.stage (l^(98/100:ℝ)) : ℝ) ≤ w.J i := by
        rw [hw.index i, Nat.cast_le]
        exact W.increasing (hI i hi)
      change (wickVertexDyadicStageLength (w.J i))^p / Real.sqrt (Real.log (w.J i)) *
          (min (l/idealColourCutRadius w i) (idealColourCutRadius w i/l))^(1/2:ℝ) ≤
        (ε/8)*weight i
      rw [← Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_right (hj _ (hStage.trans hiStage)) (Real.sqrt_nonneg _)
    _ = (ε/8)*(∑ i ∈ I, weight i) := (Finset.mul_sum _ _ _).symm
    _ ≤ (ε/8)*8 := mul_le_mul_of_nonneg_left hWeight (by positivity)
    _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
