import QG.Scalar.Measurements.Laboratory.CellExchange
import QG.Scalar.Measurements.Laboratory.ExchangeLow
import QG.Scalar.Measurements.Laboratory.PatchAddresses
import QG.Scalar.Integration.Placement.RegisteredFixedExtraction

/-! Symmetry and fixation of protected ranges for the assembled laboratory motion. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory.ElementaryPlan

open ScalarModel Canonical.RadialDelay
open Canonical.BindingRanges (Vacancy)
open Scattering.RadialRegistration (base)
open QG.Scalar.Binding.BindingPhysicalInsert (embedding)
open QG.Scalar.Binding.BindingChainAssembly (lowNumber)

set_option autoImplicit false

variable {c : Constants} {P Q : ℕ → JointPrice} (Y : ElementaryPlan c P Q)
  {M : UpperMesh} (G : ∀ j, Y.start ≤ j → Bins M j)

private theorem target_vacancy (a : Y.Slot G) (v : (Y.source G a).space) :
    ∃ I : Set ℝ, ∃ V : Vacancy (base c) I,
      V.reads (embedding (Y.target G a) (Y.source G a) v) :=
  ⟨_, Patches.patch (base c) M a.val, Y.target_reads G a v⟩

theorem motion_symmetry : (base c).θ.boundary.symmetry.equivariant (Y.motion G) := by
  refine exchange_symmetry (Y.target G) (Y.source G) ?_
    (differences_vacuum (Y.target G) (Y.source G) (Y.target_vacancy G))
  intro a
  exact ⟨Y.part M a.val.1 a.property.choose a.val.2, rfl,
    Y.part_spatial M a.val.1 a.property.choose a.val.2⟩

theorem motion_low (v : (base c).H.E) :
    Y.motion G (lowNumber (base c) v) = lowNumber (base c) v :=
  exchange_low (Y.target G) (Y.source G) (Y.target_vacancy G) v

theorem motion_strips (N : ℕ) : QG.Scalar.Integration.RegisteredHead.OnStrips (base c) N (Y.motion G) := by
  intro i _ m v hv
  exact Y.motion_vacancy G _ (fun a => Patches.patch_apart_assigned (base c) M a.val i m 0) hv

theorem motion_emission (a : QG.Scalar.Microscopic.EmissionBanks.Key) (d : ℕ) (v : (base c).H.E)
    (hv : (QG.Scalar.Microscopic.EmissionBanks.depthPatch (base c) a d).reads v) : Y.motion G v = v :=
  Y.motion_vacancy G _ (fun b => Patches.patch_apart_emission (base c) M b.val a d) hv

end QG.Scalar.Measurements.Laboratory.ElementaryPlan
