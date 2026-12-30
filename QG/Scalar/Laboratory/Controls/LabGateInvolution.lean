import QG.Scalar.Laboratory.Controls.LabPointer

/-! Involutive implementations of the original three laboratory steps. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab
variable {ι : Type}

/-- The address conditions used by the three frozen gate constructions. -/
def labStepSeparated : Step ι → Prop
  | .transfer I J => live I ∧ live J ∧
      Disjoint (Set.range (Function.uncurry I)) (Set.range (Function.uncurry J))
  | .copy J => (∀ b, Function.Injective (J true b)) ∧
      (∀ b, Disjoint (Set.range (J false b)) (Set.range (J true b))) ∧
      Disjoint (Set.range (J false false) ∪ Set.range (J true false))
        (Set.range (J false true) ∪ Set.range (J true true))
  | .detect _ I J => (∀ s, Function.Injective (I s)) ∧ (∀ s, Function.Injective (J false s)) ∧
      (∀ s, Disjoint (Set.range (I s)) (Set.range (J false s))) ∧
      Disjoint (Set.range (I false) ∪ Set.range (J false false))
        (Set.range (I true) ∪ Set.range (J false true))

/-- An address-separated frozen step admits its involutive occupation action. -/
theorem labStep_involution {c : Constants} {x : Realized c} {w : Field x}
    [Fintype ι] {A : OscFrame w ι} (D : Ordinary A) (m : Step ι) (h : labStepSeparated m) :
    ∃ U : Unitary x.H x.H, Function.Involutive U ∧ Canonical.Timing.does D U m := by
  cases m with
  | transfer I J => exact labTransfer_involution D I J h.1 h.2.1 h.2.2
  | copy J => exact labCopy_involution D J h.1 h.2.1 h.2.2
  | detect b I J => exact labDetect_involution D b I J h.1 h.2.1 h.2.2.1 h.2.2.2

end QG.Scalar.Laboratory
