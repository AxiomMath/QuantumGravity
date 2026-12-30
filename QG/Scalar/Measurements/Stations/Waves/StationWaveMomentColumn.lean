import QG.Scalar.Measurements.Stations.Waves.StationWaveTimeColumn

/-! The complex moment column of a pair of loaded station waves. -/

noncomputable section

open Set MeasureTheory
open scoped Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveMomentColumn {l r : ℝ} (hl : 0 < l)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (n : ℤ)
    {W V : ℝ × ℝ → ℝ} (hW : ContinuousOn (fun s => W (s,r)) (Icc 0 l))
    (hV : ContinuousOn (fun s => V (s,r)) (Icc 0 l)) :
    stationWaveTimeColumn l ψ W n r + Complex.I * stationWaveTimeColumn l ψ V n r =
      ((Real.sqrt l)⁻¹ : ℝ) • (∫ s in (0:ℝ)..l,
        ((W (s,r) : ℂ) + Complex.I * (V (s,r) : ℂ)) *
          (ψ s : ℂ) * (fourier n (s : AddCircle l) : ℂ)) := by
  let c : ℂ := ((Real.sqrt l)⁻¹ : ℝ)
  let F (U : ℝ × ℝ → ℝ) (s : ℝ) : ℂ :=
    (U (s,r) : ℂ) * (ψ s : ℂ) * (fourier n (s : AddCircle l) : ℂ)
  have hFourier : Continuous (fun s : ℝ => (fourier n (s : AddCircle l) : ℂ)) :=
    (map_continuous (fourier n)).comp (AddCircle.continuous_mk' l)
  have hIntegrable (U : ℝ × ℝ → ℝ) (hU : ContinuousOn (fun s => U (s,r)) (Icc 0 l)) :
      IntervalIntegrable (F U) volume 0 l := by
    have hF : ContinuousOn (F U) (Icc 0 l) :=
      ((Complex.continuous_ofReal.comp_continuousOn hU).mul
        (Complex.continuous_ofReal.comp hψ).continuousOn).mul hFourier.continuousOn
    exact hF.intervalIntegrable_of_Icc hl.le
  have hColumn (U : ℝ × ℝ → ℝ) :
      stationWaveTimeColumn l ψ U n r = c * ∫ s in (0:ℝ)..l, F U s := by
    rw [stationWaveTimeColumn, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    simp only [F, c, Complex.ofReal_mul, Complex.real_smul]
    ring
  rw [hColumn W, hColumn V, Complex.real_smul]
  change c * (∫ s in (0:ℝ)..l, F W s) + Complex.I * (c * ∫ s in (0:ℝ)..l, F V s) = _
  rw [show ∀ a b : ℂ, c * a + Complex.I * (c * b) = c * (a + Complex.I * b) from
    fun a b => by ring]
  refine congrArg (fun x : ℂ => c * x) ?_
  rw [← intervalIntegral.integral_const_mul Complex.I,
    ← intervalIntegral.integral_add (hIntegrable W hW) ((hIntegrable V hV).const_mul Complex.I)]
  apply intervalIntegral.integral_congr
  intro s _
  dsimp [F]
  ring

end QG.Scalar.Measurements.Stations
