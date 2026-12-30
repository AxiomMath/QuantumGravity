import QG.Scalar.Integration.Placement.RegisteredShiftLabels
import QG.Scalar.Measurements.Laboratory.CellExchange

/-! The laboratory exchange is the identity on the complement of the
low test once the physical insertions also satisfy that test. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredPrincipalVacancies

open ScalarModel
open Canonical.BodyPlacement (Supported)
open Canonical.RadialDelay (UpperMesh)
open Fields (ResponseRetainedRow SpinShellObservable inner_eq_zero_of_wave_disjoint)
open Scattering.RadialRegistration (base)
open QG.Scalar.Binding.BindingPhysicalInsert (embedding)
open QG.Scalar.Dynamics.Radiation (ShiftLowTest)
open QG.Scalar.Measurements.Laboratory (Bins ElementaryPlan JointPrice exchange_fixes)

set_option autoImplicit false

/-- On the complement of the low test, both members of every matched
pair are orthogonal to the input, so the exchange fixes it. -/
theorem motion_fixes_off_shiftLowTest {c : Constants} {P Q : ℕ → JointPrice}
    (Y : ElementaryPlan c P Q) {M : UpperMesh} (G : ∀ j, Y.start ≤ j → Bins M j)
    {K : ℝ} (hK : 100 ≤ K) (w : ℝ → ℝ)
    (patch : SpinShellObservable (ResponseRetainedRow → Prop))
    (hTarget : ∀ a : Y.Slot G, ∀ u : (Y.source G a).space,
      Supported (base c) (embedding (Y.target G a) (Y.source G a) u) (ShiftLowTest c K w patch))
    (v : (base c).H.E)
    (hv : Supported (base c) v (fun n k σ => ¬ ShiftLowTest c K w patch n k σ)) :
    Y.motion G v = v := by
  have orthogonal (z : (base c).H.E)
      (hz : Supported (base c) z (ShiftLowTest c K w patch)) : ⟪z, v⟫_ℂ = 0 := by
    apply inner_eq_zero_of_wave_disjoint (x := base c)
    intro n
    filter_upwards [hz n, hv n] with k hk hOff σ hσ
    by_contra hne
    exact hOff σ hne (hk σ hσ)
  apply exchange_fixes
  rintro _ ⟨a, u, rfl⟩
  obtain ⟨z, hz⟩ := Y.source_below G a u.property
  have hSource : Supported (base c) u.val (ShiftLowTest c K w patch) :=
    hz ▸ elementaryPlan_cut_shiftLowTest Y hK w patch a.val.1 z
  exact (inner_sub_left _ _ _).trans
    (sub_eq_zero.mpr ((orthogonal _ hSource).trans (orthogonal _ (hTarget a u)).symm))

end QG.Scalar.Integration.RegisteredPrincipalVacancies
