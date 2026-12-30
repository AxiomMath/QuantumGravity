import QG.Scalar.Measurements.Stations.Waves.StationWaveEnergy
import QG.Scalar.Measurements.Stations.Variation.StationVaryFlat

/-! The flat equatorial cut bound for a propagated trace jet. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel.Null
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A physical trace family supplies integrable flat energy for each time
jet on the equatorial cut, with the same comparison constant across modes. -/
theorem stationVary_base {I : Band} {X : ℝ → ℝ} {Z : StationCellCore} {p : StationCellPoint}
    {d N : ℕ} {H B : ℝ} {A : Fin (d+1) → ℕ → ℝ} {Y : Profile} {F : ℕ → Profile}
    {mass : ModeIndex → ℝ} (h : StationTraceJets I X Z p d N H A mass Y F)
    (hB : 1 ≤ B) (hX : B⁻¹ ≤ X I.A)
    {a b : ℝ} {u v : ℝ × ℝ → ℝ} (ha : a ≤ 0) (hb : 0 < b)
    (hBox : StationWaveControl b a B d u v)
    (U : ModeIndex → ℝ × ℝ → ℝ)
    (hU : ∀ m, StationWaveField b a d (stationWavePotential id u v m) (U m) (fun i => F i m))
    {j : ℕ} (hj : j ≤ d) (m : ModeIndex) :
    IntegrableOn (fun x => stationWaveDensity (stationWaveMass id 0 m)
      (stationWaveTime (U m) j) (0,x)) (Ioc 0 b) ∧
    0 ≤ stationWaveCut b 0 0 m (U m) j ∧
      stationWaveCut b 0 0 m (U m) j ≤ B * stationWaveCut b 0 u m (U m) j := by
  obtain ⟨_, _, hInterior⟩ := stationWaveInterior hB d
  have hPhysical := (hInterior hBox m (U m) F (hU m)
    (fun i hi => h.wave_data hX m i hi) 0 ⟨ha, hb⟩ j hj).1
  have hRegular (x : ℝ) (hx : x ∈ Ioc 0 b) :
      ContDiffAt ℝ 1 (stationWaveTime (U m) j) (0,x) := by
    have hField := (hU m).regular (0,x) ha (by simpa only [zero_add] using hx.2) hx.1
    exact stationWaveTime_regular j 1
      (hField.of_le (by exact_mod_cast (show 1+j ≤ d+2 by omega)))
  exact stationVary_flat hB ha hb hBox m (U m) j hRegular
    (by simpa only [sub_zero] using hPhysical)

end QG.Scalar.Measurements.Stations
