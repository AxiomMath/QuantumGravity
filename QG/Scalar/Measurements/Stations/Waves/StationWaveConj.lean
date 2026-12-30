import QG.Scalar.BlackHoles.Records.Outgoing.ClockParseval
import QG.Scalar.Measurements.Stations.Waves.StationWaveComplex

/-! Radial conjugation reflects the time Fourier indices of real sources. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open private fourierInterval_smul_intervalIntegrable from QG.Scalar.BlackHoles.Records.Outgoing.ClockParseval

set_option autoImplicit false

/-- Pointwise complex conjugation is a real-linear isometry on radial L². -/
noncomputable def stationWaveConj :
    Lp ℂ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure ℝ) where
  toLinearMap := Complex.conjCLE.toContinuousLinearMap.compLpₗ 2 volume
  norm_map' f := by
    change ‖Complex.conjCLE.toContinuousLinearMap.compLp f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLp f] with x hx
    rw [hx]
    exact Complex.norm_conj _

theorem stationWaveConj_apply (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⇑(stationWaveConj f) =ᵐ[volume] fun x => conj (f x) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLp f

/-- Conjugation sends the normalized coefficient of a real radial path at
index n to its coefficient at the opposite index on the same interval. -/
theorem stationWaveConj_coeff {a b : ℝ} (hab : a < b)
    {f : ℝ → Lp ℝ 2 (volume : Measure ℝ)} (hf : Continuous f) (n : ℤ) :
    stationWaveConj (Records.clockColumnCoeffOn hab (stationWaveComplex ∘ f) n) =
      Records.clockColumnCoeffOn hab (stationWaveComplex ∘ f) (-n) := by
  let χ (x : ℝ) := fourier (-n) (x : AddCircle (b-a))
  let ψ (x : ℝ) := fourier n (x : AddCircle (b-a))
  let u := stationWaveComplex ∘ f
  have hKernel (x : ℝ) : stationWaveConj (χ x • u x) = ψ x • u x := by
    apply Lp.ext
    filter_upwards [stationWaveConj_apply (χ x • u x), Lp.coeFn_smul (χ x) (u x),
      Lp.coeFn_smul (ψ x) (u x), stationWaveComplex_apply (f x)] with r hc hl hr hu
    rw [hc, hl, hr]
    change conj (χ x * u x r) = ψ x * u x r
    change u x r = (f x r : ℂ) at hu
    have hχ : χ x = conj (ψ x) := fourier_neg
    rw [map_mul, hχ, hu, Complex.conj_ofReal]
    simp
  have hu : Continuous u := stationWaveComplex.continuous.comp hf
  have hInt : IntervalIntegrable (fun x => χ x • u x) volume a b :=
    fourierInterval_smul_intervalIntegrable hab (hu.intervalIntegrable a b) (-n)
  have hComm :
      (∫ x in a..b, stationWaveConj (χ x • u x)) =
        stationWaveConj (∫ x in a..b, χ x • u x) :=
    stationWaveConj.toContinuousLinearMap.intervalIntegral_comp_comm hInt
  have hSmul (c : ℝ) (v : Lp ℂ 2 (volume : Measure ℝ)) :
      stationWaveConj (c • v) = c • stationWaveConj v :=
    stationWaveConj.toContinuousLinearMap.map_smul c v
  simp only [Records.clockColumnCoeffOn, fourierCoeffOn_eq_integral, neg_neg]
  let sqrtT : ℝ := Real.sqrt (b-a)
  let invT : ℝ := 1 / (b-a)
  change stationWaveConj (sqrtT • (invT • ∫ x in a..b, χ x • u x)) =
    sqrtT • (invT • ∫ x in a..b, ψ x • u x)
  calc
    _ = sqrtT • (invT • stationWaveConj (∫ x in a..b, χ x • u x)) :=
      (hSmul _ _).trans (congrArg (sqrtT • ·) (hSmul _ _))
    _ = _ := by rw [← hComm]; simp_rw [hKernel]

end QG.Scalar.Measurements.Stations
