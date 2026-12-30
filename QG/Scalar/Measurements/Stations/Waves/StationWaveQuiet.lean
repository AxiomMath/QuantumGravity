import QG.Scalar.Measurements.Stations.Waves.StationWaveInterior

/-! Zero null trace forces zero Cauchy data on the base of the cone. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel.Null
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private stationWaveTime_zero from QG.Scalar.Measurements.Stations.Cells.StationWaveDerivative

set_option autoImplicit false

theorem stationWaveQuiet {b : ℝ} (hb : 0 < b) {q : ℝ × ℝ → ℝ}
    (hq : ContDiff ℝ ∞ q) (m : ModeIndex) {Y : ℝ × ℝ → ℝ}
    (hY : StationWaveField b 0 0 (stationWavePotential id 0 q m) Y 0) :
    ∀ x ∈ Ioc 0 b, Y (0,x) = 0 ∧ stationWaveTime Y 1 (0,x) = 0 := by
  obtain ⟨B, hB, _, hControl⟩ := stationWaveControl_compact (d := 0) (u := 0) (v := q)
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 b ×ˢ Icc 0 b))
    (fun _ _ => contDiffAt_const) (fun _ _ => (hq.of_le (by simp)).contDiffAt)
    (by simp) zero_lt_one
  have hBox := hControl b 0 fun p ht htx hx =>
    ⟨⟨ht, by linarith⟩, ⟨hx, by linarith⟩⟩
  obtain ⟨L, _, hBall⟩ := stationWaveBall hB 0
  obtain ⟨hIntegrable, _, hBound⟩ := hBall hb hBox m Y (fun _ _ _ => 0) hY
    (by simp [contDiff_const, HasCompactSupport, tsupport]) 0 le_rfl
  let W := stationWaveMass id 0 m
  let E (r : ℝ) := stationWaveDensity W Y (0,r)
  have hCut : (∫ r in (0:ℝ)..b, E r) ≤ 0 := by
    simpa [stationWaveCut, stationWaveTime_zero, stationWaveWeight, stationCellTraceEnergy,
      E, W] using hBound
  have hMassEq : W = fun p => 1 + angular m / p.2^2 := by
    funext p
    simp [W, stationWaveMass]
  have hW (r : ℝ) : 1 ≤ W (0,r) := by
    rw [hMassEq, le_add_iff_nonneg_right]
    unfold angular
    positivity
  have hNonneg (r : ℝ) : 0 ≤ E r := by
    have hWr := zero_le_one.trans (hW r)
    unfold E stationWaveDensity
    positivity
  have hInterval : IntervalIntegrable E volume 0 b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
    simpa only [stationWaveTime_zero] using hIntegrable
  intro x hx
  have hHalf : x/2 < b := by linarith [hx.1, hx.2]
  have hContinuous : ContinuousOn E (Icc (x/2) b) := by
    intro r hr
    have hr₀ : 0 < r := by linarith [hx.1, hr.1]
    have hMass : ContDiffAt ℝ 1 W (0,r) := by
      have hSnd : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => p.2) (0,r) := contDiff_snd.contDiffAt
      rw [hMassEq]
      exact (contDiffAt_const (c := (1:ℝ))).add
          ((contDiffAt_const (c := angular m)).div (hSnd.pow 2)
            (pow_ne_zero _ hr₀.ne'))
    have hReg : ContDiffAt ℝ 2 Y (0,r) := by
      simpa using hY.regular (0,r) le_rfl (by simpa using hr.2) hr₀
    exact ((stationWaveCurrent hMass hReg).1.continuousAt.comp
      (f := fun s : ℝ => ((0:ℝ),s))
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  have hZero : E x = 0 := by
    refine le_antisymm ?_ (hNonneg x)
    by_contra! hPos
    have hSmall := intervalIntegral.integral_pos hHalf hContinuous
      (fun r _ => hNonneg r) ⟨x, ⟨by linarith [hx.1], hx.2⟩, hPos⟩
    have hLe := intervalIntegral.integral_mono_interval (μ := volume)
      (show 0 ≤ x/2 by linarith [hx.1]) hHalf.le le_rfl
      (Filter.Eventually.of_forall hNonneg) hInterval
    exact hSmall.not_ge (hLe.trans hCut)
  have hValue : (Y (0,x))^2 ≤ W (0,x) * (Y (0,x))^2 := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hW x) (sq_nonneg (Y (0,x)))
  have hVelocity : stationWaveTime Y 1 (0,x) = angularSliceDeriv Y (0,x) := by
    simp only [stationWaveTime, iteratedDeriv_one, angularSliceDeriv]
  unfold E stationWaveDensity at hZero
  rw [hVelocity]
  constructor <;> nlinarith only [hValue, hZero, sq_nonneg (Y (0,x)),
    sq_nonneg (angularSliceDeriv Y (0,x)), sq_nonneg (radialSliceDeriv Y (0,x))]

end QG.Scalar.Measurements.Stations
