import QG.Scalar.Integration.Splitting.RegisteredGroupLocal

/-! Cuts in the active spatial total and the entire spectator list.
The latter includes all spectator spins. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Boson.Removal Fields

set_option autoImplicit false

def groupLegEvent (c : Constants) (d : ℕ) {n : ℕ} (B : Set Space3) (S : Set (Modes n)) :
    Set (Modes (d+n)) :=
  (joinEquiv d n).symm ⁻¹' ((groupSpatialEvent c d B) ×ˢ S)

theorem groupLegEvent_join (c : Constants) {d n : ℕ} (B : Set Space3) (S : Set (Modes n))
    (v : Modes d) (w : Modes n) :
    Removal.join v w ∈ groupLegEvent c d B S ↔ groupSpatialTotal c v ∈ B ∧ w ∈ S := by
  rw [← joinEquiv_apply (v,w)]
  change (joinEquiv d n).symm (joinEquiv d n (v,w)) ∈ groupSpatialEvent c d B ×ˢ S ↔ _
  rw [MeasurableEquiv.symm_apply_apply]
  exact Iff.rfl

theorem groupLegEvent_measurable (c : Constants) (d : ℕ) {n : ℕ}
    {B : Set Space3} {S : Set (Modes n)} (hB : MeasurableSet B) (hS : MeasurableSet S) :
    MeasurableSet (groupLegEvent c d B S) :=
  ((groupSpatialEvent_measurable c d hB).prod hS).preimage (joinEquiv d n).symm.measurable

def GroupLegCuts (c : Constants) {a b n : ℕ}
    (T : Lp ℂ 2 (dm (a+n)) →L[ℂ] Lp ℂ 2 (dm (b+n))) : Prop :=
  ∀ (B : Set Space3) (S : Set (Modes n)) (hB : MeasurableSet B) (hS : MeasurableSet S) u,
    T (hardModeCut (groupLegEvent_measurable c a hB hS) u) =
      hardModeCut (groupLegEvent_measurable c b hB hS) (T u)

end QG.Scalar.Integration.RegisteredSplitting
