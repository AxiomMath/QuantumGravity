import QG.Scalar.Measurements.Stations.Waves.StationWaveApprox

/-! Approximate both transported columns while controlling their joint price. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Scalar.Fields QG.Scalar.Geometry

namespace QG.Scalar.Measurements.Stations

open private stationWave_label_dense from QG.Scalar.Measurements.Stations.Waves.StationWaveApprox

set_option autoImplicit false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => FrameOp × FrameOp

theorem stationWaveColumnApprox {c : Constants} {A : FrameOp}
    {q : List (Factor)} {r : Label → ℂ} {z : Amp} (hz : Amplitude z)
    (E : amplitudeSpace →L[ℝ] Lp ℂ 2 (volume : Measure ℝ)) {L M : ℝ}
    (price : ∀ w u : Label, |(r w).re - (r u).im| ≤
      ‖E (amplitudePoint (amplitude_valid c.quantum w)) +
        Complex.I • E (amplitudePoint (amplitude_valid c.quantum u))‖ * L)
    (h : ‖E (stationWaveUndo A q (amplitudePoint hz)) +
      Complex.I • E (stationWaveUndo A q (Complex.I • amplitudePoint hz))‖ * L ≤
        2 * (M * normAmp z)) :
    StationWaveApprox c A q r hz M := by
  let G (w : Label) := amplitudePoint (amplitude_valid c.quantum w)
  let target := (stationWaveUndo A q (amplitudePoint hz),
    stationWaveUndo A q (Complex.I • amplitudePoint hz))
  let cost (p : amplitudeSpace × amplitudeSpace) : ℝ :=
    ‖E p.1 + Complex.I • E p.2‖ * L
  have hCost : Continuous cost :=
    (((E.continuous.comp continuous_fst).add
      ((E.continuous.comp continuous_snd).const_smul Complex.I)).norm).mul_const L
  have hDense : DenseRange (Prod.map G G) :=
    (stationWave_label_dense c).prodMap (stationWave_label_dense c)
  intro ε hε
  obtain ⟨δ, hδ, hNear⟩ := Metric.continuousAt_iff.mp hCost.continuousAt ε hε
  obtain ⟨⟨w, u⟩, hp⟩ := Metric.denseRange_iff.mp hDense target _ (lt_min hδ hε)
  rw [dist_comm] at hp
  change dist (G w, G u) target < min δ ε at hp
  have hClose := hp.trans_le (min_le_right δ ε)
  rw [Prod.dist_eq, max_lt_iff] at hClose
  have hw := hClose.1.le
  have hu := hClose.2.le
  rw [dist_eq_norm] at hw hu
  have hCostNear : |cost (G w, G u) - cost target| < ε := by
    simpa only [Real.dist_eq] using hNear (hp.trans_le (min_le_left δ ε))
  have hTarget : cost target ≤ 2 * (M * normAmp z) := h
  have hPrice : |(r w).re - (r u).im| ≤ cost (G w, G u) := price w u
  refine ⟨w, u, hw, hu, hPrice.trans ?_⟩
  linarith only [(abs_lt.mp hCostNear).2, hTarget]

end QG.Scalar.Measurements.Stations
