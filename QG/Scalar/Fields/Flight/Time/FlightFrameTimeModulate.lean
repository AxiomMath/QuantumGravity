import QG.Scalar.Fields.Flight.Grazing.FlightGrazingFourier
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingSeriesL2
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingTaylorWord

/-! Transfer the physical grazing-series remainder to the Fourier L² space. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Measurements.Stations QG.Scalar.Geometry MeasureTheory
open scoped SchwartzMap

open private grazingAngularFourier grazingAngularFourier_norm grazingAngularFourier_schwartz
  from QG.Scalar.Fields.Flight.Grazing.FlightGrazingFourier

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

local notation "Env" => 𝓢(Space3, ℂ)
theorem flight_frame_time_modulate :
    ∃ C ≥ (1:ℝ), ∀ {l B : ℝ}, 0 < l → 0 ≤ B → ∀ y : Space3,
    ∀ {k : ℕ} (w f : Env) (u : ∀ i : ℕ, (Fin (i+1) → PilotGrazingCoordinate) → Env)
      (d : ℂ) (a : ∀ i : ℕ, (Fin (i+1) → PilotGrazingCoordinate) → ℂ),
    (∀ z, (1+‖l • (z-y)‖)^3 * ‖w z - (d * f z +
      ∑ i ∈ Finset.range k, ∑ v, a i v * u i v z)‖ ≤ (l * Real.sqrt l) * B) →
    let H := fun g : Env => (faceFlatComplexFourier g).toLp 2 volume
    ‖H w - (d • H f + ∑ i ∈ Finset.range k, ∑ v, a i v • H (u i v))‖ ≤ C * B := by
  obtain ⟨C, hC, hL2⟩ := pilotGrazingSeries_L2
  refine ⟨C, hC, ?_⟩
  intro l B hl hB y k w f u d a hRem H
  let R : Env := w - (d • f + ∑ i ∈ Finset.range k, ∑ v, a i v • u i v)
  have hPoint (z : Space3) : (1+‖l • (z-y)‖)^3 * ‖R z‖ ≤ (l * Real.sqrt l) * B := by
    simpa only [R, sub_apply, add_apply, sum_apply, smul_apply, smul_eq_mul] using hRem z
  obtain ⟨hLp, hBound⟩ := hL2 hl hB y R R.continuous.aestronglyMeasurable hPoint
  let T : Env →L[ℂ] FourierLp := grazingAngularFourier.comp (SchwartzMap.toLpCLM ℂ ℂ 2 volume)
  have hTH (g : Env) : T g = H g := by
    apply Lp.ext
    exact (grazingAngularFourier_schwartz g).trans ((faceFlatComplexFourier g).coeFn_toLp 2 volume).symm
  have hMap : T R = H w - (d • H f + ∑ i ∈ Finset.range k, ∑ v, a i v • H (u i v)) := by
    simp only [R, map_sub, map_add, map_smul, map_sum]
    simp only [hTH]
  have hRep : R.toLp 2 volume = hLp.toLp (⇑R) :=
    Lp.ext ((R.coeFn_toLp 2 volume).trans hLp.coeFn_toLp.symm)
  rw [← hMap]
  change ‖grazingAngularFourier (R.toLp 2 volume)‖ ≤ C * B
  rw [grazingAngularFourier_norm, hRep]
  exact hBound

end QG.Scalar.Fields
