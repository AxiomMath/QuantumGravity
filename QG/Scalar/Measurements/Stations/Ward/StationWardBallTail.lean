import QG.Scalar.Measurements.Stations.Ward.StationWardHalf
import QG.Scalar.Measurements.Stations.Ward.StationWardBallLocal
import QG.Scalar.Measurements.Stations.Ward.StationWardBallNorm
import QG.Scalar.Measurements.Stations.Waves.StationWaveBallMoment

/-! The enlarged momentum band captures the half-weighted amplitude. -/

open QG.ScalarModel QG.Boson Metric MeasureTheory Set

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWardBallTail :
    ∃ C > (0:ℝ), ∀ {R n q M : ℝ}, 1 < R → 1 ≤ n → 1 ≤ q → 0 ≤ M →
      ∀ {v : Amp}, Amplitude v → StationWardDomain (ampLp v) →
      (∀ s ≥ (2:ℝ), n > R*(1+s^2) ∨ R*n < 1+s^2 →
        ∀ p : Space3, ‖p‖ = 1 → ∀ f : Amp, Annular f → normAmp f = 1 →
        tsupport f ⊆ ball (s^2 • p) 10 → |(pairAmp f v).im| ≤ M/(q+s^2)^17) →
      let z := stationWardUp (ampLp v)
      ‖z - stationWardBand (n/(6*R)) (6*R*n) z‖ ≤ C*M/q^14 := by
  obtain ⟨C, hC, hBall⟩ := stationWardBallNorm
  refine ⟨2*C, mul_pos two_pos hC, ?_⟩
  intro R n q M hR hn hq hM v hv hd test z
  have hR₀ : 0 < R := zero_lt_one.trans hR
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hq₀ : 0 ≤ q := zero_le_one.trans hq
  let S : Set Space3 := {k | 1 + ‖k‖ ∈ Ico (n/(6*R)) (6*R*n)}
  let U := z - stationWardBand (n/(6*R)) (6*R*n) z
  have hTail : ∀ᵐ k ∂(volume : Measure Space3), (k ∈ S → U k = 0) ∧
      ‖U k‖ ≤ Real.sqrt (1+‖k‖) * ‖(ampLp v) k‖ := by
    filter_upwards [Lp.coeFn_sub z (stationWardBand (n/(6*R)) (6*R*n) z),
      stationWardBand_apply (n/(6*R)) (6*R*n) z, stationWardUp_apply hd] with k hSub hBand hUp
    change ⇑U k = (⇑z - ⇑(stationWardBand (n/(6*R)) (6*R*n) z)) k at hSub
    change stationWardBand (n/(6*R)) (6*R*n) z k = S.indicator (⇑z) k at hBand
    change z k = Real.sqrt (1+‖k‖) • (ampLp v) k at hUp
    simp only [hSub, Pi.sub_apply, hBand]
    by_cases hk : k ∈ S
    · rw [indicator_of_mem hk, sub_self, norm_zero]
      exact ⟨fun _ => rfl, mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)⟩
    · refine ⟨fun hk' => (hk hk').elim, ?_⟩
      rw [indicator_of_notMem hk, sub_zero, hUp, norm_smul,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hInt (a : RealFrameAmbient) : Integrable (fun k : Space3 => ‖a k‖ ^ 2) :=
    (Lp.memLp a).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  let A := 2*M/q^14
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hLocal (y : Space3) :
      (∫ k in closedBall y 1, ‖U k‖ ^ 2) ≤ (A/(1+‖y‖)^2)^2 := by
    obtain ⟨s, hs, hsq, p, hp, near, _⟩ := stationWaveBallMoment y
    have hY : 1+‖y‖ ≤ 1+s^2 := add_le_add le_rfl (hsq ▸ le_max_right 4 ‖y‖)
    have hWeights (k : Space3) (hk : k ∈ closedBall y 1) :
        1+s^2 ≤ 5*(1+‖k‖) ∧ 1+‖k‖ ≤ 2*(1+s^2) := by
      have hDist : ‖k-y‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hk
      have hKY := norm_sub_norm_le k y
      have hYK := norm_sub_norm_le y k
      rw [norm_sub_rev y k] at hYK
      have hMax : max 4 ‖y‖ ≤ 4+5*‖k‖ :=
        max_le (by linarith only [norm_nonneg k])
          (by linarith only [hDist, hYK, norm_nonneg k])
      exact ⟨by rw [hsq]; linarith only [hMax],
        by linarith only [hY, hDist, hKY, sq_nonneg s]⟩
    by_cases hAway : n > R*(1+s^2) ∨ R*n < 1+s^2
    · have hMass := stationWardBallLocal hv (div_nonneg hM (by positivity)) near
        (test s hs hAway p hp)
      have hScale : (2*(1+s^2))*(M/(q+s^2)^17) ≤ A/(1+‖y‖)^2 := by
        have hDen : q^14 * (1+s^2)^3 ≤ (q+s^2)^17 := by
          calc
            _ ≤ (q+s^2)^14 * (q+s^2)^3 := by
              exact mul_le_mul
                (pow_le_pow_left₀ hq₀ (le_add_of_nonneg_right (sq_nonneg s)) 14)
                (pow_le_pow_left₀ (by positivity) (add_le_add hq le_rfl) 3)
                (by positivity) (by positivity)
            _ = _ := (pow_add _ 14 3).symm
        dsimp only [A]
        rw [← mul_div_assoc, div_div]
        refine (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_
        calc
          _ = 2*M*(q^14*((1+s^2)*(1+‖y‖)^2)) := by ring
          _ ≤ 2*M*(q^14*(1+s^2)^3) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [show (1+s^2)^3 = (1+s^2)*(1+s^2)^2 by ring]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hY 2) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left hDen (by positivity)
      calc
        _ ≤ ∫ k in closedBall y 1, (2*(1+s^2))^2 * ‖(ampLp v) k‖^2 := by
          refine integral_mono_ae (hInt U).integrableOn
            ((hInt (ampLp v)).const_mul _).integrableOn ?_
          filter_upwards [ae_restrict_of_ae hTail, ae_restrict_mem measurableSet_closedBall]
            with k hTailK hk
          have hWeight := (Real.sqrt_le_self_iff.mpr (Or.inr
            (le_add_of_nonneg_right (norm_nonneg k)))).trans (hWeights k hk).2
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (hTailK.2.trans (mul_le_mul_of_nonneg_right hWeight (norm_nonneg _))) 2
        _ = (2*(1+s^2))^2 * ∫ k in closedBall y 1, ‖(ampLp v) k‖^2 := integral_const_mul _ _
        _ ≤ (2*(1+s^2))^2 * (M/(q+s^2)^17)^2 := mul_le_mul_of_nonneg_left hMass (sq_nonneg _)
        _ = ((2*(1+s^2))*(M/(q+s^2)^17))^2 := (mul_pow _ _ _).symm
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hScale 2
    · have hLower : n ≤ R*(1+s^2) := le_of_not_gt fun h => hAway (Or.inl h)
      have hUpper : 1+s^2 ≤ R*n := le_of_not_gt fun h => hAway (Or.inr h)
      have hIn (k : Space3) (hk : k ∈ closedBall y 1) : k ∈ S := by
        obtain ⟨hal, hau⟩ := hWeights k hk
        have hL := hLower.trans (mul_le_mul_of_nonneg_left hal hR₀.le)
        have hU := hau.trans (mul_le_mul_of_nonneg_left hUpper zero_le_two)
        change n/(6*R) ≤ 1+‖k‖ ∧ 1+‖k‖ < 6*R*n
        exact ⟨(div_le_iff₀ (by positivity)).mpr
          (by nlinarith only [hL, mul_pos hR₀ (show 0 < 1+‖k‖ by positivity)]),
          by nlinarith only [hU, mul_pos hR₀ hn₀]⟩
      have hZero : (∫ k in closedBall y 1, ‖U k‖^2) = 0 := by
        calc
          _ = ∫ k in closedBall y 1, (0:ℝ) := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_of_ae hTail, ae_restrict_mem measurableSet_closedBall]
              with k hTailK hk
            simp only [hTailK.1 (hIn k hk), norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
          _ = 0 := integral_zero _ _
      rw [hZero]
      exact sq_nonneg _
  change ‖U‖ ≤ 2*C*M/q^14
  calc
    _ ≤ C*A := hBall hA U hLocal
    _ = _ := by dsimp only [A]; ring

end QG.Scalar.Measurements.Stations
