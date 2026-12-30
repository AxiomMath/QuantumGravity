import QG.Scalar.Integration.Experiments.RegisteredPaidClock
import QG.Scalar.Laboratory.Newton.Shear.NewtonProfileOpening

/-! The exponential rate of the actual colour profiles and the
annular calibration are paid at the same stage. Both position floors
can then be imposed on the masks of the physical word. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering QG.Scalar.Laboratory
open Scattering.ParticleCalibration
open RegisteredContinuation RegisteredNearby RegisteredSplitting
open RegisteredSplitting.ColourSeries

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable {c : Constants} {A : CollisionData} {S : RadialRegistration.Selection c A}
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → NewtonLocalGroup c} {shell : ℕ → Op completedHilbert}
    {J : ℝ} {a : Canonical.BH.Pair J} {I : ScheduleInputs}
    {extra : StageSchedule I → ScheduleInputs} {clock : RegisteredClockStarts a I extra}
    {E : ScheduleInputs} {price cost rate : ℕ → ℝ} {N : ℕ}

/-- Both prices follow from the single free cost of paid_clock.
The stage map, transitions and floor agree literally. -/
theorem profile_windows {W : Canonical.RadialDelay.Windows} {first : ℕ}
    (tests : WindowTests E (einsteinEnergyStageCost c price (newtonWindowCost cost rate)) W first) :
    WindowTests E (einsteinEnergyStageCost c price cost) W first ∧
    WindowTests E (newtonWindowCost cost rate) W first := by
  constructor
  · intro u hu
    obtain ⟨h, rest⟩ := tests u hu
    exact ⟨(max_le_max (le_max_left _ _) le_rfl).trans h, rest⟩
  · intro u hu
    obtain ⟨h, rest⟩ := tests u hu
    exact ⟨(le_max_left _ _).trans h, rest⟩

local notation "stage" => (fun k => S.design.windows.stage (r k))
local notation "s" => clock.schedule N

/-- Choose both distance floors once, before the compact Newton
centres, the momentum pulse and the precision. The global position
estimate is on the very same mask as the local motion. -/
theorem ClockWords.with_profiles (words : ClockWords S Y motion shell clock N)
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows S.blocks.trialPower)
    (arcs : ∃ D₀ : ℕ → ℝ, ∀ d ≥ D₀,
      NewtonProfileArcs c s visible stage Y.K (Y.A true) (nearTest c S.design.g d)) :
    ∀ᶠ first : ℕ in atTop, N ≤ first ∧
      (∀ j ≥ first, r visible < r j / 128 ∧ j₀ + 2 ≤ stage j) ∧
    ∃ w : ℕ → ℝ, (∀ j, 0 < w j ∧ w j ≤ (r j ^ 500)⁻¹) ∧
    ∀ modes : ℕ → Set HitLeg, (∀ j, IsCompact (modes j)) →
    ∀ (dim : ℕ → ℕ) (ε : ℕ → ℝ), (∀ j, 0 < ε j) →
    ∃ space species : ℕ → ℝ, (∀ j, r j ^ 1000 ≤ space j ∧ r j ^ 210 ≤ species j) ∧
    ∀ d d' : ℕ → ℝ, space ≤ d → species ≤ d' →
    (∀ j, Captures c (nearBand_measurable c j) (nearTest c S.design.g d j)
        (modes j) (dim j) (r j) (ε j) ∧
      Captures c (speciesBand_measurable c j) (speciesTest c S.design.g d' j)
        (modes j) (dim j) (r j) (ε j) ∧
      NewtonPositionTransfer c j (nearTest c S.design.g d j) (w j)) ∧
    ∃ W : PhysicalWord S Y motion s first d d' shell,
      Ultrasoft (outerWord W.U₀ W.Ug W.Sa W.Ss W.R) ∧
      (∀ l ≤ first, W.Windows (clock.schedule l)) ∧
      NewtonProfileArcs c s visible stage Y.K (Y.A true) (nearTest c S.design.g d) ∧
      (NewtonMomentumProfiles c (Y.A true) S.design.windows rate →
        NewtonMomentumColour c s visible stage Y.K (Y.A true) (nearTest c S.design.g d)) := by
  obtain ⟨D₀, global⟩ := arcs
  unfold ClockWords at words
  filter_upwards [words] with first ready
  obtain ⟨le, starts, w, hw, positions⟩ := ready
  refine ⟨le, starts, w, hw, ?_⟩
  intro modes compact dim ε positive
  obtain ⟨D, D', floors, use⟩ := positions modes compact dim ε positive
  refine ⟨fun j => max (D j) (D₀ j), D',
    fun j => ⟨(floors j).1.trans (le_max_left _ _), (floors j).2⟩, ?_⟩
  intro d d' hd hd'
  obtain ⟨capture, W, soft, gates⟩ := use d d' (fun j => (le_max_left _ _).trans (hd j)) hd'
  have profiles : NewtonProfileArcs c s visible stage Y.K (Y.A true) (nearTest c S.design.g d) :=
    global d (fun j => (le_max_right _ _).trans (hd j))
  exact ⟨capture, W, soft, gates, profiles, fun h => (profiles.opening windows h).colour⟩

end QG.Scalar.Integration.Marked
