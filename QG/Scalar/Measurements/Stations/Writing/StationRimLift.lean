import QG.Scalar.Measurements.Stations.Writing.StationRimFourier
import QG.Scalar.Measurements.Stations.Writing.StationWeylCost
import QG.Scalar.Measurements.Stations.Pulses.StationQuadratic

/-! The scaled spectral formula on the full laboratory split. -/

noncomputable section

open MeasureTheory
open scoped FourierTransform

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Recognition QG.Witness QG.Spectral

set_option autoImplicit false

/-- The Fourier formula amplifies the field multiplier on the actual
split, with the same scaling on every laboratory vector. -/
theorem stationRimLift {H K Y : Hilbert} (S : Sectors H) (J : Split H K Y)
    {g : Amp} {A : Spectrum H} (hU : Stone A (fun t : ℝ => S.displacement (t • g)))
    (f : SchwartzMap ℝ ℂ) {d : ℝ} (hd : 0 < d) (v : Y.E) :
    Integrable (fun ξ : ℝ => (𝓕 f) ξ • stationWeyl S J ((2 * Real.pi * ξ / d) • g) v) ∧
    J.left.pull (A.bounded (fun r => (d:ℂ) * f (r/d))) v =
      (d:ℂ) • ∫ ξ : ℝ, (𝓕 f) ξ • stationWeyl S J ((2 * Real.pi * ξ / d) • g) v := by
  obtain ⟨B, hB, _⟩ := stationSpectrumOnLeft J A
  let U (t : ℝ) : Unitary Y Y := unitaryPhase B (waveBB t)
    (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hStone : Stone B U := stoneOfGroup _ (fun _ _ => rfl)
  have hLift (t : ℝ) (u : Y.E) : U t u = stationWeyl S J (t • g) u := by
    have he : A.bounded (wave t) = unitaryOp (S.displacement (t • g)) :=
      ContinuousLinearMap.ext fun a => (hU.1 t a).symm
    change B.bounded (wave t) u = J.left.pull (unitaryOp (S.displacement (t • g))) u
    rw [hB, he]
  let symbol : ℝ → ℂ := fun r => (d : ℂ) * f (r / d)
  let time (ξ : ℝ) := 2 * Real.pi * ξ / d
  let integrand (u : Y.E) (ξ : ℝ) := (𝓕 f) ξ • stationWeyl S J (time ξ • g) u
  have hFormula (u : Y.E) : Integrable (integrand u) ∧
      B.bounded symbol u = (d : ℂ) • ∫ ξ : ℝ, integrand u ξ := by
    simpa only [hLift] using stationRimFourier hStone f hd u
  have hOperator : J.left.pull (A.bounded symbol) = B.bounded symbol := by
    apply onTotal (pairTotal J)
    rintro ⟨a, b⟩
    let E := pairWith J b
    have hOriginal := stationRimFourier hU f hd a
    have hIntegral : E (∫ ξ : ℝ, (𝓕 f) ξ • S.displacement (time ξ • g) a) =
        ∫ ξ : ℝ, integrand (J.pair a b) ξ := by
      rw [← E.integral_comp_comm hOriginal.1]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ξ => by
        change E ((𝓕 f) ξ • S.displacement (time ξ • g) a) =
          (𝓕 f) ξ • J.left.pull (unitaryOp (S.displacement (time ξ • g))) (J.pair a b)
        rw [map_smul, J.first]
        rfl
    rw [J.first]
    change E (A.bounded symbol a) = B.bounded symbol (J.pair a b)
    rw [hOriginal.2, map_smul, hIntegral, (hFormula (J.pair a b)).2]
  exact ⟨(hFormula v).1, (DFunLike.congr_fun hOperator v).trans (hFormula v).2⟩

end QG.Scalar.Measurements.Stations
