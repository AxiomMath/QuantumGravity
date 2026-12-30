import QG.Scalar.Dynamics.Radiation.ThinShells.BroadSelectedActive
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadGapWait
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadGapObservation
import QG.Scalar.Fields.Newton.Activation.HighSelectedInactive
import QG.Scalar.Fields.Newton.Evolution.HighInactiveObservation

/-! Use the selected radial wait and observation on the near-gap branch. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation Fields QG.Spectral
open QG.Canonical.BindingRanges
open QG.Scalar.Geometry (CalibrationFit)
open QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredEnergyOrigin (Probe Grants operating)
open private broad_factor_low from QG.Scalar.Dynamics.Radiation.ThinShells.BroadSelectedShare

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

/-- Only the nonzero radial waits and the final observation on the strict
complement of the inactive cone remain after the two colour comparisons. -/
def BroadFarSteps {X : Realized c} (W : Canonical.RadialDelay.Windows) (δ a : ℝ)
    (e₀ : Canonical.Background (base c)) (e : Canonical.Background X)
    (f : Factors X) (T : Sectors X.H) (L b : ℕ → ℝ)
    (P : (ℕ → ℕ) → (ℕ → Amp) → Prop) : Prop :=
  (∀ {φ x u v}, StrictMono φ → P φ x →
    BroadShareExpansion c W δ a (L ∘ φ) (b ∘ φ) x u v →
    (∀ᶠ n in atTop, let E := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage W (L (φ n)))^(-6:ℝ) < E ∧
        (L (φ n))^(99/100:ℝ) ≤ L (φ n)*E ∧
        L (φ n)^(95/100:ℝ) < L (φ n)*E - ‖L (φ n) • flux (toEnergy c (x n))‖) →
    ∀ t : ℝ, t ≠ 0 → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      BroadActiveWait e₀ (lateShear c) W δ a
        f T (L ∘ φ ∘ ψ) (b ∘ φ ∘ ψ) (P (φ ∘ ψ)) (x ∘ ψ) u t) ∧
  (∀ {φ}, StrictMono φ →
    ¬ Tendsto (fun n => (b (φ n))^2 * Real.sqrt
      (1+(W.stage ((L (φ n))^5):ℝ))) atTop (𝓝 0) →
    BroadShareObservation e W δ a f T (L ∘ φ) (b ∘ φ)
      (fun p => P φ p ∧ ¬ BroadLowClock c W (L ∘ φ) p ∧
        ∀ᶠ n in atTop, let E := xNorm 0 (toEnergy c (p n))^2
          (broadShareStage W (L (φ n)))^(-6:ℝ) < E ∧
            (L (φ n))^(99/100:ℝ) ≤ L (φ n)*E ∧
            L (φ n)^(95/100:ℝ) < L (φ n)*E - ‖L (φ n) • flux (toEnergy c (p n))‖))

/-- Free-flight closure and the far-gap estimates on the same family of reached centres. -/
def BroadGapSteps {X : Realized c} (e₀ : Canonical.Background (base c))
    (e : Canonical.Background X) (f : Factors X) (T : Sectors X.H) (L b : ℕ → ℝ) : Prop :=
  ∃ P : (ℕ → ℕ) → (ℕ → Amp) → Prop, P id 0 ∧
    (∀ {φ p ψ}, StrictMono φ → P φ p → StrictMono ψ → P (φ ∘ ψ) (p ∘ ψ)) ∧
    (∀ {φ p z}, StrictMono φ → P φ p → BroadEntry c (L ∘ φ) (b ∘ φ) p →
      Annular (amplitude c.hbar z) → P φ (broadKick (lateShear c) (L ∘ φ) (b ∘ φ) z p)) ∧
    (∀ {φ p}, StrictMono φ → P φ p → BroadEntry c (L ∘ φ) (b ∘ φ) p →
      ∀ t : ℝ, P φ (fun n => freeFlight t (p n))) ∧
    BroadReachPass cube Z.window δ S.blocks.a L b P ∧
    BroadActivePairs Q L b P ∧
    BroadFarSteps S.design.windows δ S.blocks.a e₀ e f T L b P

set_option backward.isDefEq.respectTransparency false in
private theorem broad_gap_active_of_factors {bits : ℕ → ℕ} {widths : ℕ → ℝ} {C₀ : ℝ}
    (trial : RegisteredContinuation.ChosenTrial S.fit completedSectors bits widths C₀)
    (hU : U.fit = S.fit) (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hW : TrialOnsets S.design.windows) (hδ : 0 < δ)
    (hSpace : (Einstein.opening_square_space Y hW S.design.g).choose ≤ D₀)
    (hFirst : 1 ≤ S.design.windows.stage (r first))
    {L b : ℕ → ℝ} (hs : SmallSignal L b) :
    let P := calibratedPrincipal S cal rad (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)) V
    let F := P.extend binding clock occupied emission
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    BroadGapSteps S Z Q D.e e f completedSectors L b →
    ∀ {u r}, closing c u → Canonical.ReturnWave e u r →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        BroadFittedPath e f completedSectors (lateShear c) u (L ∘ φ) (b ∘ φ) := by
  intro P F plans op f e hSteps u rWave hclose hr
  obtain ⟨Reached,h₀,hSub,hK,hFree,hPass,hPair,hHigh,hObs⟩ := hSteps
  let X := D.final F plans.1 (op .final)
  obtain ⟨hCoeff,hLowSteps⟩ := broad_factor_low S cal rad Z V
    binding clock occupied emission m k ps G D Q
  have hSignal {φ : ℕ → ℕ} (hφ : StrictMono φ) : SmallSignal (L ∘ φ) (b ∘ φ) :=
    ⟨hs.1.comp hφ.tendsto_atTop,hs.2.comp hφ.tendsto_atTop⟩
  obtain ⟨φ,y,v,hφ,hReach,hy,hPath,hFit⟩ := broad_share_return_extract (e := D.e)
    (X := X) (f := f) (S := completedSectors) Z.scheduled hW hδ
    S.fit.region.a_pos hs hK
    (broad_turn_extract Q hF hPay hδ hW hSpace hFirst hs hSub hPass hPair
      (X := X) (f := f) (T := completedSectors) (by
        intro l p q sign h
        obtain ⟨⟨U',hU⟩,hVac⟩ := h
        exact ⟨⟨U',hU.graph,hU.price⟩,hVac⟩))
    (broad_gap_wait (e := D.e) (X := X) (f := f) (S := completedSectors)
      hW hδ S.fit.region.a_pos hs hCoeff hSub (by
        intro φ p hφ hp hEntry hl t
        exact ⟨hFree hφ hp hEntry t,(hLowSteps (hSignal hφ) hEntry hl).1 t⟩) (by
        intro φ x u v hφ hp hx hGap t _
        exact high_selected_inactive_wait S trial D F plans.1 (op .final) rad hU rfl
          (hSignal hφ) hGap Z hδ hx t (hFree hφ hp hx.entry t)) hHigh)
    h₀ hCoeff hclose hr
  exact broad_gap_observation (X := X) (e := e) (f := f) (S := completedSectors)
    hW hs hSub (fun hφ hEntry hl => (hLowSteps (hSignal hφ) hEntry hl).2)
    (fun hφ => high_selected_inactive_observation S trial D F plans.1 (op .final) rad hU rfl
      (hSignal hφ) δ)
    hObs hclose hr hφ hReach hy hPath hFit

set_option backward.isDefEq.respectTransparency false in
theorem broad_gap_active_of_selected {bits : ℕ → ℕ} {widths : ℕ → ℝ} {C₀ : ℝ}
    (trial : RegisteredContinuation.ChosenTrial S.fit completedSectors bits widths C₀)
    (hU : U.fit = S.fit) (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l)
    (hW : TrialOnsets S.design.windows) (hδ : 0 < δ)
    (hSpace : (Einstein.opening_square_space Y hW S.design.g).choose ≤ D₀)
    (hFirst : 1 ≤ S.design.windows.stage (r first))
    {L b : ℕ → ℝ} (hs : SmallSignal L b) :
    let P := calibratedPrincipal S cal rad (Z.regular (outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R)) V
    let F := A.family H P
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let f := D.factors F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    BroadGapSteps S Z Q D.e e f completedSectors L b →
    ∀ {u r}, closing c u → Canonical.ReturnWave e u r →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        BroadFittedPath e f completedSectors (lateShear c) u (L ∘ φ) (b ∘ φ) := by
  intro P F
  exact broad_gap_active_of_factors S cal rad Z V F.binding F.clockRotation
    F.occupied F.emission m k ps G D Q trial hU hF hPay hW hδ hSpace hFirst hs

end QG.Scalar.Dynamics.Radiation
