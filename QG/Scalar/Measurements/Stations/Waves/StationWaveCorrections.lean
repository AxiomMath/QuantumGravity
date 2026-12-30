import QG.Scalar.Fields.Flight.Screen.FlightFramePhysical
import QG.Scalar.Fields.Flight.Optics.FlightWavePolarized
import QG.Scalar.Measurements.Stations.StationLaunchMenus

/-! Off-time tests for finite corrections of the equatorial normalization. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical.Null Canonical.Stations Fields QG.Scalar.Geometry
open Geometry.Dirichlet (StationaryEnergy)
open Barriers (modes)
open private frame_comp from QG.Scalar.Fields.Flight.Screen.FlightFrameProduct
open private frame_enlarge from QG.Scalar.Fields.Flight.Screen.FlightFramePhysical

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ ε cap l : ℝ} {p : Param} {S : History → Tangent}
    {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint} {B : SeedBox e hχ b τ p}

/-- Only the action on physical labels enters the two polarized limits.
The test on the second line of the estimate has the actual shell projection. -/
def StationWaveCorrections (c : Constants) (b : ℝ) {l : ℝ} (hl : 0 < l)
    (W : Label → ModeIndex → QuotientPoint → ℝ) (χ₀ : QuotientPoint → ℝ)
    (A : FrameOp) (n : ℕ) (K M δ : ℝ) : Prop :=
  ∃ q : List (Factor), q.length ≤ n ∧ (∀ d ∈ q, FlightFrameFactor b K d) ∧
  ∀ T : Tangent, (∀ w : Label, (stationWaveTest c T w).val =
    (q.foldr (fun d u => NormedSpace.exp (flightFramePart d) u)
      (NormedSpace.exp A (amplitudePoint (amplitude_valid c.quantum w)))).val) →
  ∀ path : Label → ModeIndex → ℝ → Lp ℝ 2 (volume : Measure ℝ),
    (∀ w m, m.type = .odd → ∀ s,
      ⇑(path w m s) =ᵐ[volume] fun r => stationWaveLoad χ₀ (W w m) (s,r)) →
    ∀ i : ModeIndex × ℤ, i.1.type = .odd → ∀ y : flightRadialCore,
      let r := fun w => ⟪stationWaveCoeff hl (path w) i,y.val⟫_ℂ
      (0 ≤ i.2 → ∀ z, |flightWaveProbe c T r z| ≤
        2 * (M * ‖y‖ / (1+1+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13 * ‖z‖)) ∧
      ∀ H : ℝ, 1 ≤ H → |Records.dialCenteredFreq l i.2| < δ*H →
        ∀ z : QG.Scalar.Laboratory.FaceOneBody, stationWaveProjection b H z.val = z.val →
          |flightWaveProbe c T r z| ≤
            2 * (M * ‖y‖ / (1+H+(i.1.degree:ℝ)+|(i.2:ℝ)|)^13 * ‖z‖)

/-- Uniform correction prices on the normalized switch, and individual
prices for the smooth windows covering compact launch supports. -/
def StationWindowPropagation (B : SeedBox e hχ b τ p)
    (Q : Param × QuotientPoint → QuotientPoint) : Prop :=
  ∀ D ≥ (0:ℝ), ∀ A : ↥(closedBall p B.r) → FrameOp,
    (∀ θ, FlightFrameSlice B θ.val D (A θ)) →
    ∀ W : ↥(closedBall p B.r) → Label → ModeIndex → QuotientPoint → ℝ,
    (∀ θ, ∃ u v, StationWaveWard (2*b) (-b) u v (W θ) ∧
      StationOpticalWard e hχ θ.val (B.z θ.val) τ (2*b) (-b) (fun a => Q (θ.val,a)) u v (W θ)) →
    (∀ {l : ℝ} (hl : 0 < l), l < b → ∀ {χ₀ : QuotientPoint → ℝ},
      StationWaveWindow 0 l (2*b) χ₀ →
      ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo 0 l →
      (∫ s in (0:ℝ)..l, g s) = 1 →
      (∀ z : QuotientPoint, z.1 ∈ tsupport g → 0 ≤ z.2 → z.1+z.2 ≤ b →
        χ₀ =ᶠ[𝓝 z] (fun _ => 1)) →
      ∃ (n : ℕ) (K : ℝ), ∃ M ≥ (0:ℝ), ∃ δ > (0:ℝ),
        ∀ θ, StationWaveCorrections c b hl (W θ) χ₀ (A θ) n K M δ) ∧
    ∀ θ, ∀ {l : ℝ} (hl : 0 < l), l < b → ∀ {χ₀ : QuotientPoint → ℝ},
      StationWaveWindow 0 l (2*b) χ₀ →
      ∃ (n : ℕ) (K : ℝ), ∃ M ≥ (0:ℝ), ∃ δ > (0:ℝ),
        StationWaveCorrections c b hl (W θ) χ₀ (A θ) n K M δ

/-- Install the ordered correction operators in one genuine symplectic
frame and construct the physical columns at all modes and both signs. -/
theorem StationWaveCorrections.columns
    {A : StationOpticalPair B (2*b) ε cap O Q} {θ : Param} (hθ : θ ∈ closedBall p B.r)
    {C C₁ : ℝ} (V : Inverse modes (B.D θ) true C)
    (V₁ : Inverse modes (A.large.D θ) true C₁)
    (hV : StationWaveReading V (stationProbeFace (B.D θ)))
    (hV₁ : StationWaveReading V₁ (stationProbeFace (A.large.D θ)))
    {u v : QuotientPoint → ℝ} {W : Label → ModeIndex → QuotientPoint → ℝ}
    (hWard : StationOpticalWard e hχ θ (B.z θ) τ (2*b) (-b) (fun s => Q (θ,s)) u v W)
    {hl : 0 < l} (hd : l < b) {χ₀ : QuotientPoint → ℝ} (hWindow : StationWaveWindow 0 l (2*b) χ₀)
    {I : Band} {X g : ℝ → ℝ} (P : StationWaveProbes I X b (-b) 0 l u v g)
    (hPath : ∀ w m, m.type = .odd → ∀ s,
      ⇑(P.path w m s) =ᵐ[volume] fun r => stationWaveLoad χ₀ (W w m) (s,r))
    {R K M δ : ℝ} {n : ℕ} {U : FrameOp} {Y : Tangent}
    (hR : 1 ≤ R) (hM : 0 ≤ M) (hY : StationWaveFrame b R Y)
    (hLead : ∀ {f : Amp} (hf : Amplitude f), ∃ h : Amplitude (Y.direct f),
      amplitudePoint h = NormedSpace.exp U (amplitudePoint hf))
    (h : StationWaveCorrections c b hl W χ₀ U n K M δ) :
    ∃ (T : Tangent) (Z : StationWaveColumns), StationWaveFrame b (R * Real.exp (n*|K|)) T ∧
      StationWaveOffTime b l M δ Z ∧ P.tests c T hl Z := by
  obtain ⟨q,hq,hFactor,hDecay⟩ := h
  obtain ⟨X',hX,_,hProd⟩ := flight_frame_product q hFactor
  let T := tangentComp Y X'
  have hCost : q.length*K ≤ n*|K| :=
    (mul_le_mul_of_nonneg_left (le_abs_self K) (Nat.cast_nonneg q.length)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hq) (abs_nonneg _))
  have hR' := zero_le_one.trans hR
  have hFrame : StationWaveFrame b (R * Real.exp (n*|K|)) T :=
    frame_enlarge (frame_comp hR' (Real.exp_pos _).le hY hX)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hCost) hR')
  have hTest (w : Label) : (stationWaveTest c T w).val =
      (q.foldr (fun d u => NormedSpace.exp (flightFramePart d) u)
        (NormedSpace.exp U (amplitudePoint (amplitude_valid c.quantum w)))).val := by
    obtain ⟨hf,he⟩ := hLead (amplitude_valid c.quantum w)
    obtain ⟨_,he'⟩ := (hProd hf).1
    rw [← he]
    exact congrArg Subtype.val he'
  obtain ⟨Z,hTests,hCore⟩ := flight_optical_columns A hθ V V₁ hV hV₁ hl
    (hd.trans A.lengths.1) hWindow hWard P hPath T
  refine ⟨T,Z,hFrame,?_,hTests⟩
  have hEquiv := flight_wave_polarized (δ := δ) P c T hl Z hM hCore
  simp only [sub_zero] at hEquiv
  exact hEquiv.mpr (hDecay T hTest P.path hPath)

end QG.Scalar.Measurements.Stations
