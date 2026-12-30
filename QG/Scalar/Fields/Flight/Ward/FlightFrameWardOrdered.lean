import QG.Scalar.Fields.Flight.Ward.FlightFrameWardPair
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardFrame
import QG.Scalar.Fields.Flight.Ward.FlightFrameWardEchoes

/-! The physical tangent, its smooth inverse and both carrier
separations on the exact chart of the outer Ward cone. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson QG.Scalar.Geometry QG.Scalar.Measurements.Stations QG.Scalar.Laboratory
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Symbol" => Space3 → Space3 → ℂ

/-- The optical pair can be chosen after the low chart. Its labels
coincide with those on any prescribed registered box throughout the
closed prior. Both bounds hold before choosing a mark or a test. -/
theorem flight_frame_ward_ordered {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {τ : ℝ} (hχ : Completion χ) (F : EinsteinFlow c)
    (hFlow : e.flow = F.flow) (hLift : e.lift = F.base.lift)
    (hSize : e.small ≤ F.size) (hRadius : e.radius ≤ F.base.radius)
    (ht : e.time ≤ F.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen F e M)
    (hτ : 0 < τ) {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k))
    (hVU : ∀ u, V (U u) = u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ cap ∈ Ioc (0:ℝ) δ, ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ D : StationLowDomain e χ τ a,
    ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
      let y : Param := (Real.pi*c.G*η^2,a)
      ∀ B : SeedBox e hχ b τ y, B.r = r →
      ∃ Y : SeedBox e hχ b τ y, Y.r = B.r ∧
        (∀ θ ∈ closedBall y B.r, Y.z θ = B.z θ) ∧
        Nonempty (StationOpticalPair Y (2*b) D.ε cap D.O D.F) ∧
        ∀ m : ℕ, ∃ (I : Set (Time)) (p : Time → Function3) (n : ℕ)
          (g : Fin n → Param → ℝ → Factor)
          (G : Component → Component → Fin (n+1) → Time → Symbol),
          FlightFrameTimeScreen F V Y D.F m I p g G ∧
          let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
          FlightFrameWardEchoes F V Y D.F W m ∧
          ∃ R ≥ (1:ℝ), ∀ θ ∈ closedBall y B.r, ∃ T : Tangent,
            StationWaveFrame b R T ∧ StationWaveFrame b R (tangentInv T) ∧
            (∀ {f : Amp} (hf : Amplitude f), ∃ v : Amplitude (T.inverse f),
              amplitudePoint v = W θ 0 (amplitudePoint hf)) ∧
            ∀ {f : Amp}, Amplitude f →
              (∀ i : ℕ, Amplitude (weightedAmp f (fun k => flightFrameOffset 2 0 k ^ i))) →
              SmoothEnergy (T.inverse f) := by
  obtain ⟨δ₀,h₀,screen⟩ := flight_frame_time_screen F hτ hFlow hLift hRadius hU hV hVU hχ
  obtain ⟨δ₁,h₁,echo⟩ := flight_frame_ward_echoes F hτ hFlow hLift hV hχ
  let cap := min δ (min δ₀ δ₁)
  have hc : 0 < cap := lt_min hδ (lt_min h₀ h₁)
  have hc₀ : cap ≤ δ₀ := (min_le_right ..).trans (min_le_left ..)
  have hc₁ : cap ≤ δ₁ := (min_le_right ..).trans (min_le_right ..)
  have pair := flight_frame_ward_pair hχ F hFlow hLift hSize hRadius ht hGreen hτ hc
  refine ⟨cap,⟨hc,min_le_left ..⟩,?_⟩
  filter_upwards [pair,screen,echo] with a pa sa ea
  intro D
  filter_upwards [pa D,sa,ea] with b pb sb eb
  filter_upwards [pb,sb,eb] with η pη sη eη
  filter_upwards [pη,sη,eη] with r pr sr er
  intro y B hB
  obtain ⟨Y,hY,⟨A⟩⟩ := pr
  have same : Y.r = B.r := hY.trans hB.symm
  refine ⟨Y,same,?_,⟨A⟩,?_⟩
  · intro θ hθ
    exact (Y.label θ (Y.covers (same.symm ▸ hθ))).trans (B.label θ (B.covers hθ)).symm
  intro m
  obtain ⟨I,p,n,g,G,h⟩ := sr Y hY A hc₀ m
  obtain ⟨R,hR,hFrame⟩ := h.ward_frame hτ hLift hRadius
  exact ⟨I,p,n,g,G,h,er Y hY A hc₁ h,R,hR,fun θ hθ => hFrame θ (same.symm ▸ hθ)⟩

end QG.Scalar.Fields
