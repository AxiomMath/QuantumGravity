import QG.Scalar.Measurements.Stations.Waves.StationWaveSmooth
import QG.Scalar.Measurements.Stations.Waves.StationWaveTimeColumn
import QG.Scalar.Measurements.Stations.Waves.StationWaveClosedTime
import QG.Scalar.Measurements.Stations.Waves.StationWaveColumnPrice
import QG.Scalar.Measurements.Stations.Waves.StationWaveColumnNorm
import QG.Scalar.Measurements.Stations.Waves.StationWaveColumnApprox

/-! Exact radial column bounds give the smooth two-label launch tests. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.Null Fields QG.Scalar.Geometry

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Radial" => Lp ℂ 2 (volume : Measure ℝ)

theorem StationWaveWard.columnBounds {c : Constants} {b l : ℝ}
    {u v : QuotientPoint → ℝ} {W : Label → ModeIndex → QuotientPoint → ℝ}
    (h : StationWaveWard (2*b) (-b) u v W) (hl : 0 < l) (hb : l < b)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (Z : ModeIndex × ℤ → amplitudeSpace →L[ℝ] Radial)
    (hZ : ∀ i : ModeIndex × ℤ, i.1.type = .odd → ∀ w : Label,
      ⇑(Z i (amplitudePoint (amplitude_valid c.quantum w))) =ᵐ[volume]
        (Ioc (0:ℝ) b).indicator (stationWaveTimeColumn l ψ (W w i.1) i.2))
    (A : FrameOp) {q : List (Factor)} {n : ℕ} {K M δ : ℝ}
    (hq : q.length ≤ n) (hf : ∀ d ∈ q, FlightFrameFactor b K d)
    (test : ∀ i : ModeIndex × ℤ, i.1.type = .odd →
      ∀ H : ℝ, 1 ≤ H → ∀ z : Amp, ∀ hz : Annular z, normAmp z = 1 →
      ((0 ≤ i.2 ∧ H = 1) ∨ (|Records.dialCenteredFreq l i.2| < δ*H ∧
        ∀ k ∈ tsupport z, H < 1+b*‖k‖ ∧ 1+b*‖k‖ < 2*H)) →
      let v := stationWaveUndo A q
      ‖Z i (v (amplitudePoint hz.1)) + Complex.I • Z i (v (Complex.I • amplitudePoint hz.1))‖ ≤
        2*M/(1+H+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13) :
    StationWaveBoundsOn c b l b W (fun x => ψ x.1) A n K M δ := by
  refine ⟨q, hq, hf, ?_⟩
  intro i hi f hSmooth hs r price
  let size := Real.sqrt (∫ s : ℝ, ‖f s‖^2)
  have hPrice (w u : Label) : |(r w).re - (r u).im| ≤
      ‖Z i (amplitudePoint (amplitude_valid c.quantum w)) +
        Complex.I • Z i (amplitudePoint (amplitude_valid c.quantum u))‖ * size := by
    have hw := stationWaveTimeColumn_pair hl hb hψ
      (StationWaveWard.closedTime h hl hb w hi).1 i.2 hSmooth.continuous hs
    have hu := stationWaveTimeColumn_pair hl hb hψ
      (StationWaveWard.closedTime h hl hb u hi).1 i.2 hSmooth.continuous hs
    have hNorm := stationWaveColumnNorm (hZ i hi w) (hZ i hi u)
    rw [show r w = _ from hw.2, show r u = _ from hu.2]
    exact stationWaveColumnPrice hw.1 hu.1 hSmooth.continuous hs hNorm.le
  have hApprox (H : ℝ) (hH : 1 ≤ H) (z : Amp) (hz : Annular z) (hz₁ : normAmp z = 1)
      (hTest : (0 ≤ i.2 ∧ H = 1) ∨ (|Records.dialCenteredFreq l i.2| < δ*H ∧
        ∀ k ∈ tsupport z, H < 1+b*‖k‖ ∧ 1+b*‖k‖ < 2*H)) :
      StationWaveApprox c A q r hz.1 (price H) := by
    refine stationWaveColumnApprox hz.1 (Z i) hPrice ?_
    calc
      _ ≤ (2*M/(1+H+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13) * size :=
        mul_le_mul_of_nonneg_right (test i hi H hH z hz hz₁ hTest) (Real.sqrt_nonneg _)
      _ = 2 * (price H * normAmp z) := by
        simp only [price, size, hz₁, mul_one]
        rw [div_mul_eq_mul_div, mul_assoc, mul_div_assoc]
  exact ⟨fun hSign z hz hz₁ => hApprox 1 le_rfl z hz hz₁ (Or.inl ⟨hSign, rfl⟩),
    fun H hH hGap z hz hz₁ hShell => hApprox H hH z hz hz₁ (Or.inr ⟨hGap, hShell⟩)⟩

end QG.Scalar.Measurements.Stations
