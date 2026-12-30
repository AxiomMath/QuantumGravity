import QG.Scalar.Dynamics.Einstein.Opening.OpeningSquareSpace
import QG.Scalar.Dynamics.Einstein.MarkedWords.PhysicalPrice
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialGap

/-! The radiation prices are available before choosing the physical word. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering QG.Scalar.Laboratory
open Einstein QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting
open Scattering.RadialRegistration (base)
open private radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {B : CollisionData} (S : RadialRegistration.Selection c B)
    {N j₀ visible : ℕ} {η δ : ℝ} {C : WickVertexCubeFamily N}
    {Z : Choice c C 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → NewtonLocalGroup c}
    {s : Schedule} {first : ℕ} {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}

def RadiationWordPrices (word : PhysicalWord S Y motion s first d d' shell)
    (hW : TrialOnsets S.design.windows) : Prop :=
  let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
  let U := (Z.regular Q).map
  (opening_square_space Y hW S.design.g).choose ≤ d ∧
  1 ≤ S.design.windows.stage (r first) ∧
  PowerPlacementFix (base c) S.design.windows Q.map ∧
  (∀ {t : ℝ}, 1 ≤ t → ∀ v, OccupiedSoftColumn (x := base c) c completedSectors t v →
    Q.map v = v) ∧
  (∀ sign : Bool, ShiftShellMotion c (fun _ _ => if sign then U else U.symm)) ∧
  ∃ P, BroadTrialReach S Z δ P ∧ BroadReachedPrices word P

def RadiationReady {n : ℕ} (c : Constants) (cube : WickVertexCubeFamily n) (visible j₀ : ℕ) : Prop :=
  ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
    {η δ : ℝ} {Z : Choice c cube 25 η j₀ S.design.windows}
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a), 0 < δ →
  ∀ (hW : TrialOnsets S.design.windows) {motion : Bool → NewtonLocalGroup c},
    NewtonLocalRotation Z motion →
    (∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage l) ≤ l) →
  ∀ᶠ first : ℕ in atTop, ∀ (s : Schedule) (original originalSpecies : ℕ → ℝ),
    ∃ floor species : ℕ → ℝ, original ≤ floor ∧ originalSpecies ≤ species ∧
    ∀ {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
      (word : PhysicalWord S Y motion s first d d' shell), floor ≤ d → species ≤ d' →
      RadiationWordPrices S word hW

theorem eventually_radiation_ready {n : ℕ} (c : Constants) (cube : WickVertexCubeFamily n) :
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop, RadiationReady c cube visible j₀ := by
  filter_upwards [eventually_priced_physical c] with visible hPhysical
  filter_upwards [broad_trial_prices c cube] with j₀ hPrices
  intro A S η δ Z Y hδ hW motion hRotation hPay
  obtain ⟨P, hReach, hDetector⟩ := hPrices S Y hδ hW hRotation hPay
  filter_upwards [hPhysical S Y hW,
    (S.design.windows.unbounded.comp radialDyad_tendsto).eventually_ge_atTop 1]
    with first hFloor hFirst
  intro s original originalSpecies
  obtain ⟨detector, hDetectorWords⟩ := hDetector s
  let guard := (opening_square_space Y hW S.design.g).choose
  obtain ⟨floor, species, hSpace, hSpecies, hPhysicalWords⟩ :=
    hFloor (original ⊔ (guard ⊔ detector)) originalSpecies
  refine ⟨floor, species, le_sup_left.trans hSpace, hSpecies, ?_⟩
  intro d d' shell word hd hd'
  have hGuardDetector : guard ⊔ detector ≤ d := le_sup_right.trans (hSpace.trans hd)
  obtain ⟨hFix, hOccupied, hShift, _⟩ := hPhysicalWords word hd hd'
  exact ⟨le_sup_left.trans hGuardDetector, hFirst, hFix, hOccupied, hShift,
    P, hReach, hDetectorWords word (le_sup_right.trans hGuardDetector)⟩

end QG.Scalar.Dynamics.Radiation
