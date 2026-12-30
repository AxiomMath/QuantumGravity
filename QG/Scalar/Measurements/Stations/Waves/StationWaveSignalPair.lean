import QG.Scalar.Measurements.Stations.Waves.StationWaveSignal
import QG.Scalar.Fields.Flight.Optics.FlightOpticalColumns

/-! Physical columns for the literal spacetime signal on the odd radial core. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Canonical.Null Fields
open Barriers (modes)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap : ℝ} {p θ : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint} {B : SeedBox e hχ b τ p}

theorem stationWaveSignal_pair (A : StationOpticalPair B (2*b) ε cap O Q) (hθ : θ ∈ closedBall p B.r)
    {C C₁ : ℝ} (V : Inverse modes (B.D θ) true C) (V₁ : Inverse modes (A.large.D θ) true C₁)
    (hV : StationWaveReading V (stationProbeFace (B.D θ)))
    (hV₁ : StationWaveReading V₁ (stationProbeFace (A.large.D θ)))
    {l : ℝ} (hl : 0 < l) (hd : l < b) {χ₀ : QuotientPoint → ℝ}
    (hWindow : StationWaveWindow 0 l (2*b) χ₀)
    {u v : QuotientPoint → ℝ} {W : Label → ModeIndex → QuotientPoint → ℝ}
    (hWave : StationWaveWard (2*b) (-b) u v W)
    (hWard : StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun s => Q (θ,s)) u v W)
    (T : Tangent) (i : ModeIndex × ℤ) (hi : i.1.type = .odd) (y : flightRadialCore) :
    ∃ U Z : QG.Scalar.Laboratory.FaceOneBody, ∀ path : Label → ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ),
      (∀ w m, m.type = .odd → ∀ s, ⇑(path w m s) =ᵐ[volume] fun r => stationWaveLoad χ₀ (W w m) (s,r)) →
      let r := fun w => ⟪stationWaveCoeff hl (path w) i,y.val⟫_ℂ
      FlightWavePair c T r U Z ∧ ∀ w, r w = stationWaveSignal l χ₀ (W w i.1) i.2 y.val := by
  have hb : 0 < b := hl.trans hd
  have hd' : l < 2*b := by linarith only [hb, hd]
  let I : Band := ⟨b/2,b/4,by constructor <;> linarith only [hb]⟩
  obtain ⟨P, _, hP⟩ := hWave.probes (g := 0) (by linarith only [hb] : b ≤ 2*b)
    (neg_nonpos.mpr hb.le) hd' hWindow id I (by simp [tsupport_zero])
  obtain ⟨_, _, hColumns⟩ :=
    flight_optical_columns A hθ V V₁ hV hV₁ hl hd' hWindow hWard P hP T
  obtain ⟨U, Z, hPair, _⟩ := hColumns i y
  refine ⟨U, Z, ?_⟩
  intro path hpath
  have hPathEq (w : Label) : path w i.1 = P.path w i.1 := by
    funext s
    exact Lp.ext ((hpath w i.1 hi s).trans (hP w i.1 hi s).symm)
  have hCoeff (w : Label) : stationWaveCoeff hl (path w) i = stationWaveCoeff hl (P.path w) i := by
    simp only [stationWaveCoeff, hPathEq w]
  refine ⟨?_, ?_⟩
  · simpa only [hCoeff] using hPair
  · intro w
    dsimp only
    rw [hCoeff w]
    exact stationWaveCoeff_signal hl χ₀ (W w i.1) (P.path w) i
      (P.continuous w i.1) (hP w i.1 hi) EventuallyEq.rfl

end QG.Scalar.Measurements.Stations
