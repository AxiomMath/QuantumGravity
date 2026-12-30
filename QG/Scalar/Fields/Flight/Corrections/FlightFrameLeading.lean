import QG.Scalar.Fields.Flight.Columns.FlightFrameEntrance
import QG.Scalar.Fields.Flight.Time.FlightFrameSpectrum
import QG.Scalar.Fields.Flight.Corrections.FlightFrameLog
import QG.Scalar.Fields.Flight.Screen.FlightFrameCompression
import QG.Scalar.Fields.Flight.Screen.FlightFrameProduct

/-! The initial normalization of `sp:III:frame-geoslices` on the entire station prior, in
the original one-particle coordinates. -/

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Geometry
open Geometry.Dirichlet (StationaryEnergy)
open QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

attribute [local instance] flightFrameTopology

/-- Half the logarithm of the ratio D at spatial metric λ times
the identity uses D = 1/λ on the tensor and D = λ on the scalar. -/
def flightFrameScale : Component → ℝ
  | .inl _ => -(1/2)
  | .inr _ => 1/2

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}

/-- The physical diagonal logarithm on the same ADM slice. The
spatial equality at the origin uses the actual stationary field. -/
def FlightFrameSlice (B : SeedBox e hχ b τ center) (θ : Param) (D : ℝ) (A : FrameOp) : Prop :=
  let y := energyData c (B.z θ)
  let lam := fun z => 1 + (e.lift y).1.1 z
  (∀ z, 1 ≤ lam z) ∧
  (∀ z, spatialMetric c y (e.lift y) z = lam z • (1:Mat3)) ∧
  (∀ z : Space3, z ≠ 0 → lam z = (B.A θ).ψ (0,‖z‖)^4) ∧
  ∃ d : Component → Space3 → ℂ, (∀ a, Measurable (d a) ∧ Integrable (d a)) ∧
    (∀ a z, radialAngularInverse (d a) z =
      ((flightFrameScale a * Real.log (lam z) : ℝ) : ℂ)) ∧
    (∀ a, ∀ j : ℕ, j ≤ 8 →
      let g := fun k : Space3 => (1+b*‖k‖)^j * ‖d a k‖
      Integrable g ∧ lpNorm g 1 volume ≤ D) ∧
    FlightFrameKernel d A ∧ flightFramePart (A,A) = A

/-- An exact symplectic normalization with the actual principal
logarithm as exponent, before any inverse-frequency corrections.
One constant gives all eight inverse graphs on the closed prior. -/
theorem flight_frame_leading (B : SeedBox e hχ b τ center) (hτ : 0 < τ)
    (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) :
    ∃ M ≥ (0:ℝ), ∃ D ≥ (0:ℝ), ∀ θ ∈ closedBall center B.r, ∃ (A : FrameOp) (T : Tangent),
      FlightFrameSlice B θ D A ∧ FlightFrameFactor b M (A,A) ∧
      StationWaveFrame b (Real.exp M) T ∧ StationWaveFrame b (Real.exp M) (tangentInv T) ∧
      ∀ {f : Amp} (hf : Amplitude f),
        (∃ h : Amplitude (T.direct f),
          amplitudePoint h = (NormedSpace.exp A) (amplitudePoint hf)) ∧
        (∃ h : Amplitude (T.inverse f),
          amplitudePoint h = (NormedSpace.exp (-A)) (amplitudePoint hf)) := by
  obtain ⟨K,hK,hSlot⟩ := flight_frame_entrance B hτ E hLift hRadius
  obtain ⟨C,hC,hLog⟩ := flight_frame_log hK zero_lt_one
  have hb := B.spans.1.le
  obtain ⟨D,hD,hSpec⟩ := flight_frame_spectrum hb hC
  refine ⟨‖radialAngularFactor‖ * D,mul_nonneg (norm_nonneg _) hD,D,hD,?_⟩
  intro θ hθ
  let f := (e.lift (energyData c (B.z θ))).1.1
  obtain ⟨hf,hEnd,hFloor,hMetric,hADM,hJets⟩ := hSlot θ hθ
  have hSmooth : ContDiff ℝ 2 (fun z => Real.log (1 + f z)) :=
    (contDiff_const.add (hf 2)).log (fun z => (zero_lt_one.trans_le (hFloor z)).ne')
  have hLim : Tendsto (fun z => Real.log (1 + f z)) (Bornology.cobounded Space3) (𝓝 0) := by
    have hl : Tendsto (fun z => 1 + f z) (Bornology.cobounded Space3) (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1:ℝ))).add hEnd
    simpa only [Real.log_one] using hl.log one_ne_zero
  have hScale (a : Component) : |flightFrameScale a| ≤ 1 := by
    cases a <;> norm_num [flightFrameScale]
  have h (a : Component) := hLog hf hFloor hJets (flightFrameScale a) (hScale a)
  choose d hd hi hPhys hGraph using fun a =>
    hSpec (f := fun z => flightFrameScale a * Real.log (1 + f z))
      (contDiff_const.mul hSmooth) (by simpa only [mul_zero] using hLim.const_mul (flightFrameScale a))
      (h a).1 (h a).2
  obtain ⟨A,hA,hPart,hFactor⟩ := flight_frame_compression hb hD d hd hi hGraph
  obtain ⟨T,hT,hT',hBoth⟩ := flight_frame_factor hFactor
  rw [hPart] at hBoth
  exact ⟨A,T,⟨hFloor,hMetric,hADM,d,fun a => ⟨hd a,hi a⟩,hPhys,hGraph,hA,hPart⟩,hFactor,hT,hT',hBoth⟩

end QG.Scalar.Fields
