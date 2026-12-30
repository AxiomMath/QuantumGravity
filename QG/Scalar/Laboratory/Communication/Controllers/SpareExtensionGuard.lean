import QG.Scalar.Measurements.Laboratory.GuardExtension
import QG.Scalar.Measurements.Laboratory.PatchAddresses
import QG.Scalar.Integration.Placement.RegisteredSparePatch

/-! Spare vacancy generators are fixed by the laboratory exchange. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory.Patches

open ScalarModel Canonical.BindingRanges
open Canonical.RadialDelay (UpperMesh)
open QG.Scalar.Binding.BindingVacancyBanks
open QG.Scalar.Binding.VacancyPatchBanks (five_shapes six_shapes)

set_option autoImplicit false

/-- Every slot of the laboratory patch is apart from the spare patch,
regardless of the spare energy window. -/
theorem patch_apart_spare {c : Constants} (x : Realized c) (M : UpperMesh)
    (a : ℕ × ℕ) (interval : Set ℝ) (b : ℕ × ℕ) :
    (patch x M a).apart (QG.Scalar.Binding.vacancyFramePatch x interval (QG.Scalar.Integration.spareLabel b)) := by
  have hApart (k : ℕ) :
      (QG.Scalar.Binding.vacancyFramePatch x (stripWindow (strip M a)) (label (a, k))).apart
        (QG.Scalar.Binding.vacancyFramePatch x interval (QG.Scalar.Integration.spareLabel b)) := by
    apply QG.Scalar.Binding.vacancyFramePatch_apart
    intro h
    have hPair : Nat.pair (Nat.pair 3 a.1) (Nat.pair a.2 k) =
        Nat.pair (Nat.pair 2 b.1) b.2 := emissionLabel.injective h
    have hTag : (3 : ℕ) = 2 := (Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp hPair).1).1
    exact (by decide : (3 : ℕ) ≠ 2) hTag
  constructor
  · change Disjoint (QG.Scalar.Binding.VacancyPatchBanks.bank x (strip M) label a).five.shapes
      (QG.Scalar.Binding.vacancyFramePatch x interval (QG.Scalar.Integration.spareLabel b)).five.shapes
    rw [five_shapes, Set.disjoint_iUnion_left]
    exact fun k => (hApart k).1
  · change Disjoint (QG.Scalar.Binding.VacancyPatchBanks.bank x (strip M) label a).six.shapes
      (QG.Scalar.Binding.vacancyFramePatch x interval (QG.Scalar.Integration.spareLabel b)).six.shapes
    rw [six_shapes, Set.disjoint_iUnion_left]
    exact fun k => (hApart k).2

end QG.Scalar.Measurements.Laboratory.Patches

namespace QG.Scalar.Measurements.Laboratory.ElementaryPlan

open ScalarModel Boson Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open private spare_inner from QG.Scalar.Integration.Placement.RegisteredSparePatch

set_option autoImplicit false

variable {c : Constants} {P Q : ℕ → JointPrice} (Y : ElementaryPlan c P Q)
    {M : UpperMesh} (G : ∀ j, Y.start ≤ j → Bins M j)

/-- The exchange fixes the closed linear span of generators outside the
source labels that have no scalar vacancy waves or read a spare patch. -/
theorem motion_spare_span (S : Set completedHilbert.E)
    (off : ∀ u ∈ S, OutsideLabels (base c) u)
    (spare : ∀ u ∈ S, QG.Scalar.Binding.MovingCompatibility.NoScalarVacancyWaves (base c) u ∨
      ∃ (interval : Set ℝ) (a : ℕ × ℕ),
        (QG.Scalar.Binding.vacancyFramePatch (base c) interval (QG.Scalar.Integration.spareLabel a)).reads u)
    (v : completedHilbert.E) (hv : v ∈ closure (Submodule.span ℂ S : Set completedHilbert.E)) :
    Y.motion G v = v := by
  refine Y.motion_span G S off ?_ v hv
  intro u hu slot w hw
  exact spare_inner (base c) (Patches.patch (base c) M slot.val)
    (Patches.patch_apart_spare (base c) M slot.val) (spare u hu) hw

end QG.Scalar.Measurements.Laboratory.ElementaryPlan
