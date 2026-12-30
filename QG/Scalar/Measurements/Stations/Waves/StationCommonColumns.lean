import QG.Scalar.Measurements.Stations.Waves.StationWaveSmooth

/-! Physical columns at a prescribed common window over the closed prior. -/

noncomputable section

open Set Metric MeasureTheory

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.Null Fields QG.Scalar.Geometry
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap : ℝ} {p : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint} {B : SeedBox e hχ b τ p}

/-- Install the physical columns and both estimates for a prescribed window on the prior. -/
theorem StationOpticalPair.commonColumns
    (A : StationOpticalPair B (2*b) ε cap O Q)
    (hτ : 0 < τ) (E : Geometry.Dirichlet.StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    {C : ℝ} (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C)
    (V₁ : ∀ θ ∈ closedBall p A.large.r, Inverse modes (A.large.D θ) true C)
    (hV : ∀ θ hθ, StationWaveReading (V θ hθ) (stationProbeFace (B.D θ)))
    (hV₁ : ∀ θ hθ, StationWaveReading (V₁ θ hθ) (stationProbeFace (A.large.D θ)))
    {l : ℝ} (hl : 0 < l) (hd : l < b)
    {χ₀ : QuotientPoint → ℝ} (hw : StationWaveWindow 0 l (2*b) χ₀)
    (W : ↥(closedBall p B.r) → Label → ModeIndex → QuotientPoint → ℝ) :
    ∃ D₀ ≥ (0:ℝ), ∃ Y : ↥(closedBall p B.r) → FrameOp,
      (∀ θ, FlightFrameSlice B θ.val D₀ (Y θ)) ∧
    ∀ {n : ℕ} {K M δ : ℝ}, 0 ≤ M →
      (∀ θ, StationWaveSmoothBounds c b l (W θ) χ₀ (Y θ) n K M δ) →
    ∃ R > (0:ℝ), ∃ L > (0:ℝ), ∀ θ : ↥(closedBall p B.r),
    ∀ {u v : QuotientPoint → ℝ}, StationWaveWard (2*b) (-b) u v (W θ) →
    StationOpticalWard e hχ θ.val (B.z θ.val) τ (2*b) (-b) (fun s => Q (θ.val,s)) u v (W θ) →
    ∀ {I : Band} {X g : ℝ → ℝ} (P : StationWaveProbes I X b (-b) 0 l u v g),
    (∀ w m, m.type = .odd → ∀ s,
      ⇑(P.path w m s) =ᵐ[volume] fun r => stationWaveLoad χ₀ (W θ w m) (s,r)) →
    ∃ (T : Tangent) (Z : StationWaveColumns), StationWaveFrame b R T ∧
      StationWaveOffTime b l M δ Z ∧ StationWaveSigned L Z ∧ P.tests c T hl Z := by
  obtain ⟨R,_,hR,D₀,hD₀,slices⟩ := flight_frame_physical B hτ E hLift hRadius 0 0 0
  choose Y hY frames using fun θ : ↥(closedBall p B.r) => slices θ.val θ.property
  have leading (θ : ↥(closedBall p B.r)) : ∃ T : Tangent, StationWaveFrame b R T ∧
      ∀ {f : Amp} (hf : Amplitude f), ∃ h : Amplitude (T.direct f),
        amplitudePoint h = NormedSpace.exp (Y θ) (amplitudePoint hf) := by
    obtain ⟨T,hT,_,hAct⟩ := frames θ [] le_rfl (by simp)
    exact ⟨T,hT,fun hf => (hAct hf).1⟩
  choose T₀ hT₀ hLead using leading
  obtain ⟨L,hL,launch⟩ := A.launchUniform
  refine ⟨D₀,hD₀,Y,hY,?_⟩
  intro n K M δ hM tests
  refine ⟨R * Real.exp (n*|K|),mul_pos (zero_lt_one.trans_le hR) (Real.exp_pos _),L,hL,?_⟩
  intro θ u v hWave hWard I X g P hPath
  have outer : θ.val ∈ closedBall p A.large.r := by rw [A.same]; exact θ.property
  have corr := (tests θ).corrections (A := A) θ.property (V θ.val θ.property) (V₁ θ.val outer)
    (hV _ _) (hV₁ _ _) hWave hWard hl hd hw hM
  obtain ⟨T,Z,hFrame,hOff,hTests⟩ :=
    corr.columns (A := A) θ.property (V θ.val θ.property) (V₁ θ.val outer)
      (hV _ _) (hV₁ _ _) hWard hd hw P hPath hR hM (hT₀ θ) (hLead θ)
  have hSigned := (launch θ.property (V θ.val θ.property) (V₁ θ.val outer)
    (hV _ _) (hV₁ _ _) hWard hl (hd.trans A.lengths.1) hw P hPath T).1 Z hTests
  exact ⟨T,Z,hFrame,hOff,hSigned,hTests⟩

end QG.Scalar.Measurements.Stations
