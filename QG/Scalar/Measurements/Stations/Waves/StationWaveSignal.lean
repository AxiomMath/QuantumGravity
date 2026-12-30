import QG.Scalar.Measurements.Stations.Waves.StationWavePolynomialPair
import QG.Scalar.Measurements.Stations.Waves.StationWaveWindow

/-! A spacetime integral for the pairing with one loaded radial Fourier coefficient. -/

noncomputable section

open MeasureTheory QG.ScalarModel.Null
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private clockColumnCoeffOn_inner from QG.Scalar.Measurements.Stations.Waves.StationWavePolynomialPair

/-- Pair a loaded radial input against the time harmonic and a radial representative. -/
def stationWaveSignal (l : ℝ) (χ W : ℝ × ℝ → ℝ) (n : ℤ) (y : ℝ → ℂ) : ℂ :=
  ∫ s in (0:ℝ)..l, ∫ r : ℝ, (stationWaveLoad χ W (s,r) : ℂ) *
    ((Real.sqrt l)⁻¹ • (fourier n (s : AddCircle l) • y r))

theorem stationWaveCoeff_signal {l : ℝ} (hl : 0 < l) (χ W : ℝ × ℝ → ℝ)
    (path : ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ)) (i : ModeIndex × ℤ)
    (hc : Continuous (path i.1))
    (hpath : ∀ s, ⇑(path i.1 s) =ᵐ[volume] fun r => stationWaveLoad χ W (s,r))
    {x : Lp ℂ 2 (volume : Measure ℝ)} {y : ℝ → ℂ} (hy : ⇑x =ᵐ[volume] y) :
    ⟪stationWaveCoeff hl path i,x⟫_ℂ = stationWaveSignal l χ W i.2 y := by
  calc
    _ = ∫ s in (0:ℝ)..l, ⟪stationWaveComplex (path i.1 s),
        (Real.sqrt l)⁻¹ • (fourier i.2 (s : AddCircle l) • x)⟫_ℂ := by
      refine (clockColumnCoeffOn_inner hl (stationWaveComplex.continuous.comp hc) i.2 x).trans ?_
      apply intervalIntegral.integral_congr
      intro s _
      simp only [Function.comp_apply, fourier_coe_apply, sub_zero]
      rfl
    _ = _ := by
      unfold stationWaveSignal
      apply intervalIntegral.integral_congr
      intro s _
      let a := (Real.sqrt l)⁻¹
      let b := fourier i.2 (s : AddCircle l)
      let X := a • (b • x)
      change ⟪stationWaveComplex (path i.1 s),X⟫_ℂ =
        ∫ r : ℝ, (stationWaveLoad χ W (s,r) : ℂ) * (a • (b • y r))
      have hX : ⇑X =ᵐ[volume] fun r => a • (b • y r) :=
        (Lp.coeFn_smul a (b • x)).trans
          (((Lp.coeFn_smul b x).trans (hy.const_smul b)).const_smul a)
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [stationWaveComplex_apply (path i.1 s), hpath s, hX] with r hComplex hLoad hRep
      rw [hComplex, hLoad, hRep, RCLike.inner_apply', Complex.conj_ofReal]

end QG.Scalar.Measurements.Stations
