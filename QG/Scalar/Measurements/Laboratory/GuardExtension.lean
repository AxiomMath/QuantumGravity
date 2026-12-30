import QG.Scalar.Measurements.Laboratory.CellExchange
import QG.Scalar.Measurements.Laboratory.PrincipalSources

/-! Auxiliary generators separated from both exchanged ranges remain fixed. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory.ElementaryPlan

open ScalarModel Boson Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open QG.Scalar.Binding.BindingPhysicalInsert (embedding)
open private closure_span_pairing_left from QG.Scalar.BlackHoles.Microscopic.Clocks.ProtectedLoanAdmitted
open private outsideLabels_inner_zero from QG.Scalar.Measurements.Laboratory.PrincipalSources

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

variable {c : Constants} {P Q : ℕ → JointPrice} (Y : ElementaryPlan c P Q)
    {M : UpperMesh} (G : ∀ j, Y.start ≤ j → Bins M j)

/-- The exchange fixes the closed linear span of generators separated
from both the label projections and the inserted patches. -/
theorem motion_span (S : Set completedHilbert.E)
    (off : ∀ u ∈ S, OutsideLabels (base c) u)
    (apart : ∀ u ∈ S, ∀ a : Y.Slot G, ∀ v,
      (Patches.patch (base c) M a.val).reads v → ⟪v, u⟫_ℂ = 0)
    (v : completedHilbert.E) (hv : v ∈ closure (Submodule.span ℂ S : Set completedHilbert.E)) :
    Y.motion G v = v := by
  apply exchange_fixes
  rintro _ ⟨a, w, rfl⟩
  refine inner_eq_zero_symm.mp (closure_span_pairing_left (x := base c) hv ?_)
  intro u hu
  have ha : Y.start ≤ a.val.1 := a.property.choose
  have hSource : ⟪u, w.val⟫_ℂ = 0 := by
    obtain ⟨z, hz⟩ := Y.source_below G a w.property
    have hj : 2 ≤ a.val.1 := (Y.ready _ ha).1.1
    exact (congrArg (fun t : (base c).H.E => ⟪u, t⟫_ℂ) hz).symm.trans
      (outsideLabels_inner_zero hj (Y.tests ha).1 (off u hu) z)
  have hTarget : ⟪u, embedding (Y.target G a) (Y.source G a) w⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (apart u hu a _ (Y.target_reads G a w))
  exact (inner_sub_right _ _ _).trans (sub_eq_zero.mpr (hSource.trans hTarget.symm))

end QG.Scalar.Measurements.Laboratory.ElementaryPlan
