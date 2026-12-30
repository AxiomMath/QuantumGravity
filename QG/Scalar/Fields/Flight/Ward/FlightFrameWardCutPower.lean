import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow
import QG.Scalar.Measurements.Stations.Waves.StationWaveMomentColumn

noncomputable section
open MeasureTheory Set
open scoped Interval ContDiff
namespace QG.Scalar.Fields
open ScalarModel ScalarModel.Null QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem flight_frame_ward_cut_power {P : ℕ} {T h : ℝ} (hT : 0 < T)
    {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T h ψ)
    {F G Z Y : QuotientPoint → ℝ} {r : ℝ} (hr : 0 < r) (k : ℤ)
    (hf : r ≤ h → ContinuousOn (fun t => F (t,r)) (Icc 0 T))
    (hg : r ≤ h → ContinuousOn (fun t => G (t,r)) (Icc 0 T))
    (he : r ≤ h → ∀ t ∈ Icc 0 T,
      F (t,r) = r^P * Z (t,r) ∧ G (t,r) = r^P * Y (t,r))
    {M : ℝ} (hM : 0 ≤ M)
    (htest : r ≤ h → ‖∫ t in (0:ℝ)..T, (ψ (t,r) : ℂ) * (fourier k (t : AddCircle T) : ℂ) *
        ((F (t,r) : ℂ) + Complex.I * (G (t,r) : ℂ))‖ ≤ M) :
    r^P * ‖stationWaveTimeColumn T (fun t => ψ (t,r)) Z k r +
      Complex.I * stationWaveTimeColumn T (fun t => ψ (t,r)) Y k r‖ ≤ (Real.sqrt T)⁻¹ * M := by
  let C (U : QuotientPoint → ℝ) := stationWaveTimeColumn T (fun t => ψ (t,r)) U k r
  let scale := (Real.sqrt T)⁻¹
  have hScale : 0 ≤ scale := inv_nonneg.mpr (Real.sqrt_nonneg T)
  change r^P * ‖C Z + Complex.I * C Y‖ ≤ scale * M
  by_cases hInside : r ≤ h
  · let c : ℂ := ((r^P : ℝ) : ℂ)
    have hc : ‖c‖ = r^P := by
      change ‖((r^P : ℝ) : ℂ)‖ = r^P
      rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr.le _)]
    have hMove (U B : QuotientPoint → ℝ)
        (hU : ∀ t ∈ Icc 0 T, U (t,r) = r^P * B (t,r)) : c * C B = C U := by
      unfold C stationWaveTimeColumn
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hT.le] at ht
      dsimp only
      rw [hU t ht]
      simp only [c, Complex.ofReal_mul]
      ring
    have hZ := hMove F Z (fun t ht => (he hInside t ht).1)
    have hY := hMove G Y (fun t ht => (he hInside t ht).2)
    have hψ : Continuous (fun t : ℝ => ψ (t,r)) :=
      cut.smooth.continuous.comp (continuous_id.prodMk continuous_const)
    have hMoment : C F + Complex.I * C G =
        scale • (∫ t in (0:ℝ)..T, (ψ (t,r) : ℂ) * (fourier k (t : AddCircle T) : ℂ) *
          ((F (t,r) : ℂ) + Complex.I * (G (t,r) : ℂ))) := by
      refine (stationWaveMomentColumn hT hψ k (hf hInside) (hg hInside)).trans ?_
      apply congrArg (fun z : ℂ => scale • z)
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      ring
    calc
      r^P * ‖C Z + Complex.I * C Y‖ = ‖c * (C Z + Complex.I * C Y)‖ := by rw [norm_mul, hc]
      _ = ‖C F + Complex.I * C G‖ := by
        rw [show c * (C Z + Complex.I * C Y) =
          c * C Z + Complex.I * (c * C Y) from by ring, hZ, hY]
      _ ≤ scale * M := by
        rw [hMoment, norm_smul, Real.norm_of_nonneg hScale]
        exact mul_le_mul_of_nonneg_left (htest hInside) hScale
  · have hZero (U : QuotientPoint → ℝ) : C U = 0 := by
      calc
        C U = ∫ t in (0:ℝ)..T, (0 : ℂ) := by
          unfold C stationWaveTimeColumn
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le hT.le] at ht
          have hOff : ψ (t,r) = 0 := image_eq_zero_of_notMem_tsupport fun hp =>
            hInside ((le_add_of_nonneg_left ht.1).trans (cut.support (t,r) hp).2.2.le)
          simp only [hOff, zero_mul, Complex.ofReal_zero]
        _ = 0 := intervalIntegral.integral_zero
    simp only [hZero, mul_zero, add_zero, norm_zero]
    exact mul_nonneg hScale hM

end QG.Scalar.Fields
