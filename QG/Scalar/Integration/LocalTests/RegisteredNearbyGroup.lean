import QG.Scalar.Integration.LocalTests.RegisteredNearbyAction
import QG.Scalar.Integration.LocalTests.RegisteredNearbyFull
import QG.Scalar.Integration.Splitting.RegisteredCommonAction

/-! Group actions of the full nearby operator and norm-convergent shell sums. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Scattering RegisteredSplitting
open Canonical.RadialDelay (Bump)
open private times_le_cocompact from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
open private fieldAction_normLimit from QG.Scalar.Integration.Splitting.RegisteredCommonAction

set_option autoImplicit false

/-- At either time end, the nearby operator sends the grouped phases to the
field closure because its action on the free orbit tends to zero. -/
theorem nearbyFull_from_group {c : Constants} (x : Realized c) (g : Bump)
    {D : ℝ} (hD : D ≠ 0) (out : Bool) :
    FieldAction out (groupFamilies x) (fieldFamilies x) (nearbyFull x g D) := by
  intro u hu
  obtain ⟨f, hf, v, rfl⟩ := groupFamilies_mem.mp hu
  simp only [map_add]
  exact (fieldClose out (fieldFamilies x)).add_mem (nearbyFull_field x g D out f hf)
    (fieldClose_zero _ ((nearbyFull_free x g hD v).mono_left (times_le_cocompact out)))

/-- The grouped field space also contains the limiting nearby action. -/
theorem nearbyFull_group {c : Constants} (x : Realized c) (g : Bump)
    {D : ℝ} (hD : D ≠ 0) (out : Bool) :
    FieldAction out (groupFamilies x) (groupFamilies x) (nearbyFull x g D) := by
  intro u hu ε hε
  obtain ⟨v, hv, hNear⟩ := nearbyFull_from_group x g hD out u hu ε hε
  exact ⟨v, groupFamilies_field x hv, hNear⟩

/-- An operator-norm sum preserves field-to-group action on the bounded
finite field families. -/
theorem field_group_hasSum {c : Constants} (x : Realized c) (out : Bool)
    {T : ℕ → Op x.H} {R : Op x.H} (h : HasSum T R)
    (act : ∀ i, FieldAction out (fieldFamilies x) (groupFamilies x) (T i)) :
    FieldAction out (fieldFamilies x) (groupFamilies x) R :=
  fieldAction_normLimit h (fun s => FieldAction.sum s T (fun i _ => act i))
    (fun _ hu => fieldFamilies_bounded hu)

end QG.Scalar.Integration.RegisteredNearby
