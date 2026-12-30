import QG.Scalar.Integration.Experiments.RegisteredNewtonPhysical
import QG.Scalar.Integration.SlowRows.RegisteredSlowPhysicalFamily
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitCalibration
import QG.Scalar.Integration.Experiments.RegisteredCommonChart

/-! One physical product at both distances. The incident and exiting
colour maps of the calibration are the first two maps of the field
word. The fourth map uses the corrected shells of the same cube. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel ScalarModel.BH Boson Fields Fields.OccupiedSandwich Scattering Witness
open Scattering.RadialRegistration (base)
open RegisteredSplitting RegisteredSplitting.ColourSeries
open RegisteredSpeciesCompression RegisteredSpeciesMotion RegisteredSpeciesConversion
open Canonical.CellFrame (decaysOnFree)

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

section Word

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : Choice c cube 25 η j₀ S.design.windows}
    (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a)
    (motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c)
    (s : Schedule) (first : ℕ) (D D' : ℕ → ℝ) (shell : ℕ → Op completedHilbert)

local notation "stage" => (fun j => S.design.windows.stage (r j))
local notation "B₀" => (c.mass * r visible / 2)
local notation "Ec" => S.fit.region.carrierStart
local notation "near" => nearTest c S.design.g D
local notation "lastTest" => speciesTest c S.design.g D'
local notation "G" => slowFamily c S.design.windows Ec S.design.g D' shell first

/-- All local rows and signed tests on the same five factors. The
transfer to the selected collision and the opening both use U₀, Ug
in the indicated order. -/
structure PhysicalWord where
  U₀ : FactorMap (elementaryBoundary c)
  Ug : FactorMap (elementaryBoundary c)
  Sa : FactorMap (elementaryBoundary c)
  Ss : FactorMap (elementaryBoundary c)
  R : FactorMap (elementaryBoundary c)
  T₀ : Bool → ℕ → Op completedHilbert
  Tg : Bool → ℕ → Op completedHilbert
  position : Position c first near
  tests : QG.Scalar.Laboratory.NewtonHitTests c s visible first stage Y.K near motion
  fitted : QG.Scalar.Laboratory.NewtonHitFitted s visible first stage Y.K near motion (lateShear c)
  localRows : FromRows c s visible first stage Y.K (Y.A false) near T₀ 1 B₀ U₀.map
  globalRows : FromRows c s visible first stage Y.K (Y.A true) near Tg 1 B₀ Ug.map
  forms : ∀ t b, ∀ᶠ d : ℝ in atTop,
    QG.Scalar.Laboratory.NewtonColourRawForm c s visible first stage (Y.K b) (Y.A t b) near d
  anchor : Anchor c S.design.windows Ec
    (occupiedAnchorRow c S.design.windows Ec S.design.g D (lateShear c).cut) Sa.map
  series : ∀ j ≥ first, let X := slowMask c S.design.windows Ec S.design.g (D' j) j
    HasSum (fun k => X * slowShell shell j k * X) (G j)
  slow : Slow c S.design.windows Ec B₀ (fun j => slowCompression c G (rareReturn_outerDyadicSlab B₀ j))
    (fun j => slowCompression c G (rareReturn_outerDyadicBoundaryWindow B₀ j)) Ss.map
  conversion : RegisteredSpeciesBlocks.Installed (RegisteredTensor.transfer S.fit.region.a_pos)
    c s stage S.fit.region.a_pos lastTest B₀ first R.map
  lastPosition : QG.Scalar.Laboratory.NewtonSoftPosition c first lastTest
  soft : QG.Scalar.Laboratory.NewtonSoftAction c completedSectors ((Sa.map.trans Ss.map).symm.trans R.map.symm)
  bands : OuterBands c B₀ (9 * 9 * (125 * 3) * 3) (outerWord U₀ Ug Sa Ss R).map
  joint : JointOrders (base c).F (outerWord U₀ Ug Sa Ss R).map
  active : ∀ v, let Q := outerWord U₀ Ug Sa Ss R
    Q.map (U₀.map (Ug.map.symm (S.fit.region.active v))) = R.map.symm (S.fit.region.active v) ∧
    Q.map.symm (R.map.symm (S.fit.region.active v)) = U₀.map (Ug.map.symm (S.fit.region.active v))
  free : decaysOnFree (base c)
    (unitaryOp (H := (base c).H) (outerWord U₀ Ug Sa Ss R).map - 1)
  reverse : decaysOnFree (base c)
    (unitaryOp (H := (base c).H) (outerWord U₀ Ug Sa Ss R).map.symm - 1)
  split : ∀ out, FieldPair (base c) out (outerWord U₀ Ug Sa Ss R).map
  calibration : ∀ {β ℓ : ℕ → ℝ} {C₀ : ℝ} (P : EinsteinStages S.fit.region β ℓ C₀),
    P.controls → 0 < C₀ → Tendsto β atTop atTop → Tendsto ℓ atTop atTop →
    (∀ᶠ t in atTop, newtonWickCost c S.blocks.a β ℓ (S.design.windows.stage t) ≤ t) →
    newtonOpeningBudget c * Real.sqrt S.blocks.a ≤ min 1 P.b₀ →
    let Zg := (Z.regular (U₀.inverse.trans Ug)).map
    (NewtonMomentumColour c s visible stage Y.K (Y.A true) near →
      QG.Scalar.Laboratory.NewtonMomentumWick S.design P completedSectors Zg (QG.Geometry.einsteinChart c).energy) ∧
    ∀ {r₀ cap horizon : ℝ} (H : RegisteredSlab c r₀ cap horizon),
      QG.Scalar.Laboratory.NewtonTrialFits H.e H.S H.δ (fun z _ t => z ≠ 0 →
        QG.Scalar.Laboratory.NewtonTurnFlight s visible stage Y.K (Y.A true) near (lateShear c)
          (c.mass * S.blocks.a) (P.rows S.design) z (H.e.flow (energyData c z) t) t) →
      QG.Scalar.Laboratory.NewtonTrialFits H.e H.S H.δ (fun z _ t =>
        QG.Scalar.Laboratory.NewtonBandWait (lateShear c) completedSectors Zg
          (c.mass * S.blocks.a) (P.rows S.design) z (H.e.flow (energyData c z) t) t .joint)

end Word

/-- Select the actual shear series before all onsets. For every
clock, both distance lower bounds may be enlarged after the signed
raw rows and all compact tests have been fixed. -/
theorem physical_rays (c : Constants) {n : ℕ} (cube : WickVertexCubeFamily n) :
    ∃ shell : ℕ → Op completedHilbert,
      (∀ᶠ k in atTop, SlowPhysical cube c (lateShear c).cut k (shell k)) ∧
    ∀ᶠ visible : ℕ in atTop, ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {j₀ : ℕ} {η δ : ℝ} {Z : Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a)
      {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}, QG.Scalar.Laboratory.NewtonLocalRotation Z motion →
      ∀ (s : Schedule), TrialOnsets S.design.windows →
      (∀ e ≥ S.fit.region.carrierStart, c.mass * r visible / 2 < c.mass * e ∧
        (Real.log e)^3 / e ≤ 1) →
    ∀ᶠ first : ℕ in atTop,
      (∀ j ≥ first, r visible < r j / 128 ∧ j₀ + 2 ≤ S.design.windows.stage (r j)) ∧
      (∀ t b, Raw c visible first (fun j => S.design.windows.stage (r j)) (Y.K b) (Y.A t b) 1) ∧
    ∃ w : ℕ → ℝ, (∀ j, 0 < w j ∧ w j ≤ (r j ^ 500)⁻¹) ∧
    ∀ modes : ℕ → Set HitLeg, (∀ j, IsCompact (modes j)) →
    ∀ (dim : ℕ → ℕ) (ε : ℕ → ℝ), (∀ j, 0 < ε j) →
    ∃ space species : ℕ → ℝ,
      (∀ j, r j ^ 1000 ≤ space j ∧ r j ^ 210 ≤ species j) ∧
    ∀ (D D' : ℕ → ℝ), space ≤ D → species ≤ D' →
      (∀ j, Captures c (nearBand_measurable c j) (nearTest c S.design.g D j)
          (modes j) (dim j) (r j) (ε j) ∧
        Captures c (speciesBand_measurable c j) (speciesTest c S.design.g D' j)
          (modes j) (dim j) (r j) (ε j) ∧
        NewtonPositionTransfer c j (nearTest c S.design.g D j) (w j)) ∧
      Nonempty (PhysicalWord S Y motion s first D D' shell) := by
  obtain ⟨C, hC, shell, hs⟩ := slow_physical_family cube c (lateShear c).cut
  refine ⟨shell, hs.mono fun _ h => h.1, ?_⟩
  filter_upwards [physical_newton c, QG.Scalar.Laboratory.newton_hit_calibration_rows c]
    with visible install localTests
  intro A S j₀ η δ Z Y motion rotation s hW hStart
  obtain ⟨floor, hit⟩ := localTests S Y rotation s
  filter_upwards [install S Y s (lateShear c).cut shell hC (hs.mono fun _ h => h.2)
    hW S.fit.region.a_pos hStart, hit] with first inst positions
  obtain ⟨starts, raw, w, hw, choose⟩ := inst
  refine ⟨starts, raw, w, hw, ?_⟩
  intro modes hModes dim ε hε
  obtain ⟨space, species, floors, atDist⟩ := choose modes hModes dim ε hε
  refine ⟨space ⊔ floor, species, fun j => ⟨(floors j).1.trans (le_sup_left (b := floor) j), (floors j).2⟩, ?_⟩
  intro D D' hD hD'
  obtain ⟨tests, fitted, applyRows⟩ := positions D (le_sup_right.trans hD)
  obtain ⟨pos, captures, U₀, Ug, Sa, Ss, R, T₀, Tg, h₀, hg, forms, anchor, series, slow, conv,
    lastPos, soft, bands, joint, active, free, rev, split⟩ := atDist D D' (le_sup_left.trans hD) hD'
  refine ⟨captures, ⟨⟨U₀, Ug, Sa, Ss, R, T₀, Tg, pos, tests, fitted, h₀, hg, forms,
    anchor, series, slow, conv, lastPos, soft, bands, joint, active, free, rev, split,
    ?_⟩⟩⟩
  intro β ℓ C₀ P hP hC₀ hβ hℓ hc small Zg
  obtain ⟨openRows, wait⟩ := applyRows U₀ Ug T₀ Tg h₀ hg forms P hP hC₀ hβ hℓ hc small
  exact ⟨openRows, fun H paths => wait (e := H.e) (T := H.S) (d := H.δ) paths⟩

end QG.Scalar.Integration.RegisteredNearby
