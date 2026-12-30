import QG.Scalar.Measurements.Stations.Waves.StationWaveCorrections
import QG.Scalar.Measurements.Stations.Waves.StationWaveCoreUnit
import QG.Scalar.Measurements.Stations.Waves.StationWaveSignalPair
import QG.Scalar.Measurements.Stations.Waves.StationWaveSignalRestrict

/-! From smooth spacetime tests on unit annular data to polarized propagation. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.Null Fields QG.Scalar.Geometry
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap l : ℝ} {p : Param}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint} {B : SeedBox e hχ b τ p}

/-- The same correction list tests both signs of the two-label pairing.
The shell test uses only annular inputs supported strictly inside the shell. -/
def StationWaveBoundsOn (c : Constants) (b l d : ℝ)
    (W : Label → ModeIndex → QuotientPoint → ℝ) (χ₀ : QuotientPoint → ℝ)
    (A : FrameOp) (n : ℕ) (K M δ : ℝ) : Prop :=
  ∃ q : List (Factor), q.length ≤ n ∧ (∀ d ∈ q, FlightFrameFactor b K d) ∧
    ∀ i : ModeIndex × ℤ, i.1.type = .odd → ∀ f : ℝ → ℂ,
      ContDiff ℝ ∞ f → tsupport f ⊆ Ioo 0 d →
      let r := fun w => stationWaveSignal l χ₀ (W w i.1) i.2 f
      let price := fun H : ℝ =>
        M * Real.sqrt (∫ s : ℝ, ‖f s‖^2) / (1+H+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13
      (0 ≤ i.2 → ∀ z : Amp, ∀ hz : Annular z, normAmp z = 1 →
        StationWaveApprox c A q r hz.1 (price 1)) ∧
      ∀ H : ℝ, 1 ≤ H → |Records.dialCenteredFreq l i.2| < δ*H →
        ∀ z : Amp, ∀ hz : Annular z, normAmp z = 1 →
        (∀ k ∈ tsupport z, H < 1+b*‖k‖ ∧ 1+b*‖k‖ < 2*H) →
          StationWaveApprox c A q r hz.1 (price H)

/-- The smooth radial tests use the full radial interval of the wave window. -/
def StationWaveSmoothBounds (c : Constants) (b l : ℝ)
    (W : Label → ModeIndex → QuotientPoint → ℝ) (χ₀ : QuotientPoint → ℝ)
    (A : FrameOp) (n : ℕ) (K M δ : ℝ) : Prop :=
  StationWaveBoundsOn c b l (2*b) W χ₀ A n K M δ

/-- The positive optical readings give the continuous probes needed to
pass from physical labels to the full space and the closed shell. -/
theorem StationWaveSmoothBounds.corrections
    {A : StationOpticalPair B (2*b) ε cap O Q} {θ : Param} (hθ : θ ∈ closedBall p B.r)
    {C C₁ : ℝ} (V : Inverse modes (B.D θ) true C)
    (V₁ : Inverse modes (A.large.D θ) true C₁)
    (hV : StationWaveReading V (stationProbeFace (B.D θ)))
    (hV₁ : StationWaveReading V₁ (stationProbeFace (A.large.D θ)))
    {u v : QuotientPoint → ℝ} {W : Label → ModeIndex → QuotientPoint → ℝ}
    (hWave : StationWaveWard (2*b) (-b) u v W)
    (hWard : StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun s => Q (θ,s)) u v W)
    (hl : 0 < l) (hd : l < b) {χ₀ : QuotientPoint → ℝ} (hw : StationWaveWindow 0 l (2*b) χ₀)
    {K M δ : ℝ} {n : ℕ} {Y : FrameOp} (hM : 0 ≤ M)
    (h : StationWaveSmoothBounds c b l W χ₀ Y n K M δ) :
    StationWaveCorrections c b hl W χ₀ Y n K M δ := by
  obtain ⟨q,hq,hFactors,tests⟩ := h
  refine ⟨q,hq,hFactors,?_⟩
  intro T hT path hPath i hi y r
  obtain ⟨U,Z,pair⟩ := stationWaveSignal_pair A hθ V V₁ hV hV₁ hl hd hw hWave hWard T i hi y
  obtain ⟨hPair,hRead⟩ := pair path hPath
  obtain ⟨f,hf,hs,hn,hEq⟩ := stationWaveSignal_restrict hw y
  have he : r = fun w => stationWaveSignal l χ₀ (W w i.1) i.2 f :=
    funext fun w => (hRead w).trans (hEq _ _)
  change FlightWavePair c T r U Z at hPair
  rw [he] at hPair ⊢
  obtain ⟨sign,shell⟩ := tests i hi f hf hs
  have price {H : ℝ} (hH : 1 ≤ H) (z : QG.Scalar.Laboratory.FaceOneBody) :
      2 * (M * Real.sqrt (∫ s : ℝ, ‖f s‖^2) /
        (1+H+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13 * ‖z‖) ≤
      2 * (M * ‖y‖ / (1+H+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13 * ‖z‖) := by
    have hH₀ := zero_le_one.trans hH
    gcongr
  constructor
  · intro hSign z
    have core := stationWaveCoreUnit hT hPair (fun _ => True)
      (fun x hx hx₁ _ => sign hSign x hx hx₁)
    exact (stationWaveCoreSign hPair (fun x hx => core x hx (fun _ _ => trivial)) z).trans
      (price le_rfl z)
  intro H hH hGap z hz
  have core := stationWaveCoreUnit hT hPair (fun k => H < 1+b*‖k‖ ∧ 1+b*‖k‖ < 2*H)
    (shell H hH hGap)
  exact (stationWaveCoreShell hPair (hl.trans hd) hH core z hz).trans (price hH z)

end QG.Scalar.Measurements.Stations
