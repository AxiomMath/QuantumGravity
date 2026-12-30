import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseSelected
import QG.Scalar.Dynamics.Einstein.Response.ResponseShareExtract
import QG.Scalar.Dynamics.Einstein.Response.ResponseForward
import QG.Scalar.Dynamics.Einstein.Response.ResponseHighStep
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseWaitExtract
import QG.Scalar.Dynamics.Einstein.Response.ResponseGapExtract
import QG.Scalar.Fields.Newton.Activation.HighSelectedInactive

/-! `sp:II:dy:shares`. The active branch on the selected slab for arbitrary Schwartz
histories. Use the two forward costs only on the large frequency side, and the physical
upper clock only above the lower bounds for the reached entrance and cone defect. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open Radiation
open private broad_factor_low from QG.Scalar.Dynamics.Radiation.ThinShells.BroadSelectedShare

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation Fields QG.Spectral
open QG.Canonical.BindingRanges
open QG.Scalar.Geometry (CalibrationFit)
open QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredEnergyOrigin (Probe Grants operating)

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {collision : CollisionData} (S : RadialRegistration.Selection c collision)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (rad : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (V : FactorMap (elementaryBoundary c))
    (binding clock occupied emission : FactorMap (elementaryBoundary c))
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N}
    {O : RegisteredReserveInputs (.marked T)} (A : Marked.Opening O) (H : A.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)
    {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)

open RegisteredSplitting (outerWord)
open RegisteredNearby (NewtonRows PhysicalWord)

variable {δ : ℝ} {visible : ℕ}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D₀ D₁ : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D₀ D₁ shell)

/-- A predicate on retained indices may track position and menu choices
through the history. Each forward price concerns one incoming frame. -/
def ResponseActiveSteps {X : Realized c} (e₀ : Canonical.Background (base c))
    (f : Factors X) (T : Sectors X.H) (L b : ℕ → ℝ) : Prop :=
  ∃ P : (ℕ → ℕ) → (ℕ → Amp) → Prop, P id 0 ∧
    (∀ {φ p ψ}, StrictMono φ → P φ p → StrictMono ψ → P (φ ∘ ψ) (p ∘ ψ)) ∧
    (∀ {φ p}, StrictMono φ → P φ p → BroadEntry c (L ∘ φ) (b ∘ φ) p → ∀ z : Label,
      P φ (fun n => scaleKickCentre (lateShear c) (L (φ n)) (p n + b (φ n) • amplitude c.hbar z))) ∧
    (∀ {φ p}, StrictMono φ → P φ p → BroadEntry c (L ∘ φ) (b ∘ φ) p →
      P φ (fun n => responseUndo (lateShear c) (L (φ n)) (p n))) ∧
    (∀ {φ p}, StrictMono φ → P φ p → BroadEntry c (L ∘ φ) (b ∘ φ) p →
      (BroadLowClock c S.design.windows (L ∘ φ) p ∨
        ∀ᶠ n in atTop, let y := toEnergy c (p n)
          let d := L (φ n) * xNorm 0 y^2
          L (φ n)^(99/100:ℝ)/4 ≤ d ∧ d - ‖L (φ n) • flux y‖ ≤ L (φ n)^(95/100:ℝ)) →
        ∀ t : ℝ, P φ (fun n => freeFlight t (p n))) ∧
    BroadReachPass cube Z.window δ S.blocks.a L b P ∧
    (∀ {φ x}, StrictMono φ → P φ x → BroadEntry c (L ∘ φ) (b ∘ φ) x →
      BroadFrequencyLarge S.design.windows (L ∘ φ) x →
      ∀ {j : ℕ → ℕ}, (∀ᶠ n in atTop, let d := L (φ n) * xNorm 0 (toEnergy c (x n))^2
        d/4 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 4*d) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ BroadForwardPrices Q (j ∘ ψ) (L ∘ φ ∘ ψ) (x ∘ ψ)) ∧
    ∀ {φ x u v}, StrictMono φ → P φ x →
      ResponseShareJet c S.design.windows δ S.blocks.a (L ∘ φ) (b ∘ φ) x u v →
      (∀ᶠ n in atTop, let E := xNorm 0 (toEnergy c (x n))^2
        (broadShareStage S.design.windows (L (φ n)))^(-6:ℝ) < E ∧
          (L (φ n))^(99/100:ℝ) ≤ L (φ n)*E) →
      (∀ᶠ n in atTop, let y := toEnergy c (x n)
        L (φ n)^(95/100:ℝ) < L (φ n) * xNorm 0 y^2 - ‖L (φ n) • flux y‖) →
      ∀ t : ℝ, t ≠ 0 → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        ResponseHighWait e₀ S.design.windows δ S.blocks.a
          f T (L ∘ φ ∘ ψ) (b ∘ φ ∘ ψ) (P (φ ∘ ψ)) (x ∘ ψ) u t

set_option backward.isDefEq.respectTransparency false in
theorem response_tracks_active_factors {bits : ℕ → ℕ} {widths : ℕ → ℝ} {C₀ : ℝ}
    (trial : RegisteredContinuation.ChosenTrial S.fit completedSectors bits widths C₀)
    (hU : U.fit = S.fit) (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hW : TrialOnsets S.design.windows) (hδ : 0 < δ)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ D₀)
    (hFirst : 1 ≤ S.design.windows.stage (r first))
    (power : PowerPlacementFix (base c) S.design.windows (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R).map)
    {R : ℝ} (hr : 0 < R) {L b : ℕ → ℝ} (hs : SmallSignal L b) :
    let P := calibratedPrincipal S cal rad (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)) V
    let F := P.extend binding clock occupied emission
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    RareReturnPrefixSquareFixation F R →
    (Tendsto (fun n => (b n)^2 * (1+(S.design.windows.stage ((L n)^5):ℝ))) atTop (𝓝 0) ∨
      ResponseActiveSteps S Z Q D.e f completedSectors L b) →
    ∀ d, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ResponseBroadTrack (D.field F plans.1 (op .final)) e (L ∘ φ) (b ∘ φ) d := by
  intro P F plans op f e hPrefix hStage
  rcases hStage with hSmall | hActive
  · exact fun d => ⟨id,strictMono_id,response_tracks_factors S cal rad Z V binding clock occupied emission m k ps G D Q
      hF hPay hW hδ power hr hs hPrefix (.inl hSmall) d⟩
  obtain ⟨Reached,h₀,hSub,hKick,hUndo,hFree,hPass,hForward,hHigh⟩ := hActive
  let X := D.final F plans.1 (op .final)
  let p := RadialRegistration.atCut F plans.1 (op .final) S.core.fullSignedPackets
  let pack : Packets X := ⟨p.inject,p.same,p.others,p.measure,p.coarea⟩
  have hCoeff := pulseCoefficientLimit pack rfl Z.scheduled (newton_cubic_contacts cube Z.window) e
  obtain ⟨hFull,hLow⟩ := broad_factor_low S cal rad Z V binding clock occupied emission m k ps G D Q
  have hAssign : Assigned X f :=
    (F.finalLaws.registeredAssignment plans.1 (op .final)
      (registeredFactors F plans.1 (op .final)) rfl rfl).1.2.2
  have hBounds : Canonical.FactorBounds f :=
    F.controlsAt (cutPowerCore c) (op .final) plans.1.registeredApproximation
  have hFix : ∀ v, QG.Scalar.Integration.SquareCap X R v → pulsePrefix f v = v := hPrefix
  have hSignal {φ : ℕ → ℕ} (hφ : StrictMono φ) : SmallSignal (L ∘ φ) (b ∘ φ) :=
    ⟨hs.1.comp hφ.tendsto_atTop,hs.2.comp hφ.tendsto_atTop⟩
  have ha := S.fit.region.a_pos
  refine response_share_track_extract (D.field F plans.1 (op .final)) e (B := whiteBasis)
    (S := completedSectors) rfl rfl hAssign hBounds hr hFix cube Z.scheduled hCoeff hW hδ ha hs
    h₀ hKick hUndo ?_ ?_
  · intro φ x u v hφ hp hx
    refine response_turn_forward Q hF hPay hδ hW hSpace hFirst hs hSub hPass hForward
      (X := X) (f := f) (T := completedSectors) ?_ hφ hp hx.entry
    intro l z y sign h
    obtain ⟨⟨U',hU⟩,hVac⟩ := h
    exact ⟨⟨U',hU.graph,hU.price⟩,hVac⟩
  · apply response_wait_select hW Z.scheduled hδ ha hs hSub
    · intro φ x hφ hp hx hl t
      exact ⟨hFree hφ hp hx (.inl hl) t,((hLow (hSignal hφ) hx hl).1 t).1⟩
    · intro φ x u v hφ hp hx hE t ht
      obtain ⟨ψ,hψ,hClock,hGap⟩ := response_gap_extract (hSignal hφ).1 hE
      have hφψ := hφ.comp hψ
      have hP := hSub hφ hp hψ
      have hJet := hx.subseq hψ.tendsto_atTop
      rcases hGap with hSmall | hLarge
      · have hWait := high_selected_inactive_response S trial D F plans.1 (op .final) rad
          hU rfl (hSignal hφψ) hSmall (X := base c) D.e hδ hJet t
          (P := Reached (φ ∘ ψ)) (hFree hφψ hP hJet.entry (.inr hSmall) t)
        exact ⟨ψ,hψ,hWait.share Z.scheduled hFull hδ ha (hSignal hφψ) hJet⟩
      · obtain ⟨χ,hχ,hWait⟩ := hHigh hφψ hP hJet hClock hLarge t ht
        exact ⟨ψ ∘ χ,hψ.comp hχ,hWait.share Z.scheduled hFull hδ ha
          (hSignal (hφψ.comp hχ)) (hJet.subseq hχ.tendsto_atTop)⟩

set_option backward.isDefEq.respectTransparency false in
theorem response_tracks_active {bits : ℕ → ℕ} {widths : ℕ → ℝ} {C₀ : ℝ}
    (trial : RegisteredContinuation.ChosenTrial S.fit completedSectors bits widths C₀)
    (hU : U.fit = S.fit) (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hW : TrialOnsets S.design.windows) (hδ : 0 < δ)
    (hSpace : (opening_square_space Y hW S.design.g).choose ≤ D₀)
    (hFirst : 1 ≤ S.design.windows.stage (r first))
    (power : PowerPlacementFix (base c) S.design.windows (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R).map)
    {R : ℝ} (hr : 0 < R) {L b : ℕ → ℝ} (hs : SmallSignal L b) :
    let P := calibratedPrincipal S cal rad (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)) V
    let F := A.family H P
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    RareReturnPrefixSquareFixation F R →
    (Tendsto (fun n => (b n)^2 * (1+(S.design.windows.stage ((L n)^5):ℝ))) atTop (𝓝 0) ∨
      ResponseActiveSteps S Z Q D.e f completedSectors L b) →
    ∀ d, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ResponseBroadTrack (D.field F plans.1 (op .final)) e (L ∘ φ) (b ∘ φ) d := by
  intro P F
  exact response_tracks_active_factors S cal rad Z V F.binding F.clockRotation F.occupied F.emission
    m k ps G D Q trial hU hF hPay hW hδ hSpace hFirst power hr hs

end QG.Scalar.Dynamics.Einstein
