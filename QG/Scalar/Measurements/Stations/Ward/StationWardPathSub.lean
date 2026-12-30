import QG.Scalar.Measurements.Stations.Ward.StationWardSpectrum
import QG.Scalar.Geometry.Normalization.DifferenceCalculus

/-! Subtract the physical low-frequency displacement in the coefficient readings. -/

noncomputable section

open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Geometry.DifferenceProof (mapSub mapValid)
open private fourierInterval_smul_intervalIntegrable from QG.Scalar.BlackHoles.Records.Outgoing.ClockParseval

theorem StationWardCoefficientRead.sub {K : StationWardColumns} {T : ℝ} {hT : 0 < T}
    {P Q : ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hP : ∀ j, Continuous (P j)) (hQ : ∀ j, Continuous (Q j))
    {F : Tangent} {f g h : Amp} (hf : Amplitude f) (hg : Amplitude g) (split : f = g+h)
    (hp : StationWardCoefficientRead K (ampLp (F.direct f)) (stationWaveCoeff hT P))
    (hq : StationWardCoefficientRead K (ampLp (F.direct g)) (stationWaveCoeff hT Q)) :
    StationWardCoefficientRead K (ampLp (F.direct h)) (stationWaveCoeff hT (P-Q)) := by
  have eq : ampLp (F.direct h) = ampLp (F.direct f) - ampLp (F.direct g) := by
    have hsub : h = f-g := by rw [split,add_sub_cancel_left]
    rw [hsub,← ampLp_sub (mapValid F.continuous.1 hf) (mapValid F.continuous.1 hg)]
    exact ampLp_congr (mapValid F.continuous.1 (amplitude_sub hf hg))
      (amplitude_sub (mapValid F.continuous.1 hf) (mapValid F.continuous.1 hg))
      (mapSub F.continuous.1 hf hg)
  intro i x hx
  have coeff : stationWaveCoeff hT (P-Q) i = stationWaveCoeff hT P i - stationWaveCoeff hT Q i := by
    have hi {W : ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ)} (hw : ∀ j, Continuous (W j)) :=
      fourierInterval_smul_intervalIntegrable hT
        ((stationWaveComplex.continuous.comp (hw i.1)).intervalIntegrable 0 T) (-i.2)
    simp only [Function.comp_apply] at hi
    simp only [stationWaveCoeff,Records.clockColumnCoeffOn,fourierCoeffOn_eq_integral,
      Function.comp_apply,Pi.sub_apply,map_sub,smul_sub]
    simpa only [smul_sub] using! congrArg
      (fun z : Lp ℂ 2 (volume : Measure ℝ) => Real.sqrt (T-0) • ((1/(T-0)) • z))
      (intervalIntegral.integral_sub (hi hP) (hi hQ))
  rw [eq,coeff,inner_sub_left,Complex.sub_re,hp i x hx,hq i x hx,
    inner_sub_left,inner_sub_left,Complex.sub_im,Complex.sub_im]
  ring

/-- A bound on the low path and on the difference controls the original
path and its velocity in the same loaded norm. -/
theorem stationWardPathSub {T : ℝ} (hT : 0 < T)
    {P Q V W : ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hP : ∀ j, Continuous (P j)) (hQ : ∀ j, Continuous (Q j))
    (hV : ∀ j, Continuous (V j)) (hW : ∀ j, Continuous (W j))
    (J : Finset ModeIndex) :
    (∑ j ∈ J, ∫ t in (0:ℝ)..T, ‖P j t‖^2 + ‖V j t‖^2) ≤
      2 * ((∑ j ∈ J, ∫ t in (0:ℝ)..T, ‖Q j t‖^2 + ‖W j t‖^2) +
        ∑ j ∈ J, ∫ t in (0:ℝ)..T, ‖(P-Q) j t‖^2 + ‖(V-W) j t‖^2) := by
  have pair (x y : Lp ℝ 2 (volume : Measure ℝ)) :
      ‖x‖^2 ≤ 2 * (‖y‖^2 + ‖x-y‖^2) := by
    have tri := norm_add_le (x-y) y
    rw [sub_add_cancel] at tri
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) tri 2,sq_nonneg (‖x-y‖-‖y‖)]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hp : Continuous (fun t => ‖P j t‖^2 + ‖V j t‖^2) :=
    ((hP j).norm.pow 2).add ((hV j).norm.pow 2)
  have hq : Continuous (fun t => ‖Q j t‖^2 + ‖W j t‖^2) :=
    ((hQ j).norm.pow 2).add ((hW j).norm.pow 2)
  have hd : Continuous (fun t => ‖P j t - Q j t‖^2 + ‖V j t - W j t‖^2) :=
    (((hP j).sub (hQ j)).norm.pow 2).add (((hV j).sub (hW j)).norm.pow 2)
  simp only [Pi.sub_apply]
  rw [← intervalIntegral.integral_add (hq.intervalIntegrable 0 T) (hd.intervalIntegrable 0 T),
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hT.le (hp.intervalIntegrable 0 T)
    (((hq.add hd).const_mul 2).intervalIntegrable 0 T)
  intro t _
  simp only [Pi.add_apply]
  linarith only [pair (P j t) (Q j t),pair (V j t) (W j t)]

end QG.Scalar.Measurements.Stations
