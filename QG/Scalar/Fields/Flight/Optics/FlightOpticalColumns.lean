import QG.Scalar.Fields.Flight.Optics.FlightOpticalLoad
import QG.Scalar.Fields.Flight.Optics.FlightWaveColumns
import QG.Scalar.Measurements.Stations.Optics.StationOpticalGraph

/-! Construct both signs on exactly the probes exported by the optical array.
The retained outer inverse evaluates the same physical variation. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open private singletonPsi singletonLapse singletonShift from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {χ : Test} {θ : Param} {τ d t ε : ℝ}
    {F : QuotientPoint → QuotientPoint}

open Canonical.Null
open Barriers (modes)

theorem flight_optical_columns {hχ : Completion χ} {b cap : ℝ} {p : Param}
    {B : SeedBox e hχ b τ p} {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint}
    (A : StationOpticalPair B d ε cap O Q)
    (hθ : θ ∈ closedBall p B.r)
    {C C₁ : ℝ} (V : Inverse modes (B.D θ) true C)
    (V₁ : Inverse modes (A.large.D θ) true C₁)
    (hV : StationWaveReading V (stationProbeFace (B.D θ)))
    (hV₁ : StationWaveReading V₁ (stationProbeFace (A.large.D θ)))
    {l : ℝ} (hl : 0 < l) (hd : l < d) {χ₀ : QuotientPoint → ℝ}
    (hWindow : StationWaveWindow 0 l d χ₀)
    {u v : QuotientPoint → ℝ} {W : Label → ModeIndex → QuotientPoint → ℝ}
    (hWard : StationOpticalWard e hχ θ (B.z θ) τ d (-b) (fun s => Q (θ,s)) u v W)
    {I : Band} {X g : ℝ → ℝ} (P : StationWaveProbes I X b (-b) 0 l u v g)
    (hPath : ∀ w m, m.type = .odd → ∀ s,
      ⇑(P.path w m s) =ᵐ[volume] fun r => stationWaveLoad χ₀ (W w m) (s,r))
    (T : Tangent) :
    ∃ K : StationWaveColumns, P.tests c T hl K ∧
      ∀ i (y : flightRadialCore), ∃ U Z,
        FlightWavePair c T (fun w => ⟪stationWaveCoeff hl (P.path w) i,y.val⟫_ℂ) U Z ∧
        K i y.val = U + Complex.I • Z := by
  obtain ⟨_,_,R,hR,_,_,hCoeff⟩ := A.coefficients
  obtain ⟨hu,hv,hUV,hBound⟩ := hCoeff θ hθ
  obtain ⟨W',_,X',D',J,_,_,hW',hWard',_,hCone,_,hRead,_⟩ :=
    A.readings hθ V V₁ hV hV₁ hu hv hUV
  have ht : -b < 0 := neg_lt_zero.mpr B.spans.1
  have hε : d < ε := by linarith only [A.lengths.2,hl,hd]
  have hSlice := A.patch.slice θ (A.covers hθ)
  rw [← B.label θ (B.covers hθ)] at hSlice
  obtain ⟨S⟩ := hSlice
  refine flight_wave_columns J hR hl hd hCone (hBound R le_rfl).2 hWindow
    (hW'.restrict le_rfl ht.le) hRead P ?_ T
  intro w m hm s
  rw [← flight_optical_load S ht hε hWard hWard' hWindow w hm]
  exact hPath w m hm s

end QG.Scalar.Fields
