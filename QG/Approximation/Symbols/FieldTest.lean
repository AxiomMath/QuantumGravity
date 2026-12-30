import QG.Approximation.Symbols.Localizers
import QG.Approximation.Symbols.TensorProfile

/-! Place a tag in a single column. Both phase slots read that column, but each flat source sees only the slot of its own field. -/

noncomputable section
open Set Filter NormedSpace
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel

variable {g s : ℕ}

abbrev Column (g s : ℕ) := Fin g ⊕ Fin s

def Slot.column : Slot g s → Column g s
  | .ricci i | .curvature i => .inl i
  | .gradient j | .velocity j => .inr j

theorem Slot.unique {x y : Slot g s} (hf : x.field = y.field) (hc : x.column = y.column) :
    x = y := by
  cases x <;> cases y <;> simp_all [Slot.column,Slot.field]

def columnValue (p : Columns g s) (k : Space3) : Column g s → Entries
  | .inl i => fun r t => analyze ((p.1 i).val r t) k
  | .inr i => fun _ _ => analyze (p.2 i) k

theorem column_read (p : Columns g s) (j : SourceTensor) (i : Slot g s) (k : Space3) :
    unshaped p j i k = if j = i.field then columnValue p k i.column else 0 := by
  cases j <;> cases i <;>
    simp [unshaped,channel,Slot.source,Slot.column,Slot.field,tensorSlot,scalarSlot,columnValue]
  all_goals rfl

def polarizationAt (j : SourceTensor) (k w : Space3) : Entries :=
  if scalarField j then fun _ _ => 1
  else fun r t => ↑(screen (normalize k) w r t)

namespace Profile
variable (f : Profile) {p : Space3} {B : ℝ} (hb : 0 < B) (hp : p ≠ 0) (w : Space3)

def column : Column g s → Columns g s
  | .inl i => (Pi.single i (f.tensorTest hb hp w),0)
  | .inr i => (0,Pi.single i (f.test hb hp))

theorem placed (i : Slot g s) (k : Space3) :
    columnValue (f.column hb hp w i.column) k i.column =
      f.valueAt B p k • polarizationAt i.field k w := by
  funext r t
  cases i <;> simp [Slot.column,Slot.field,columnValue,column,polarizationAt,
    Pi.single_eq_same,test_value,tensor_value,scalarField,Complex.real_smul]

theorem other {i j : Column g s} (h : i ≠ j) (k : Space3) :
    columnValue (f.column hb hp w j) k i = 0 := by
  funext r t
  cases i <;> cases j <;> simp only [Sum.inl.injEq,Sum.inr.injEq,ne_eq] at h <;>
    simp [columnValue,column,Pi.single_eq_of_ne,h]

theorem transmitted (z i : Slot g s) (j : SourceTensor) (k : Space3) :
    unshaped (f.column hb hp w z.column) j i k =
      if j = i.field ∧ i.column = z.column
      then f.valueAt B p k • polarizationAt i.field k w else 0 := by
  rw [column_read]
  by_cases hc : i.column = z.column
  · rw [← hc,placed]
    simp
  simp [other f hb hp w hc,hc]

theorem target (z i : Slot g s) (k : Space3) :
    unshaped (f.column hb hp w z.column) z.field i k =
      if i = z then f.valueAt B p k • polarizationAt z.field k w else 0 := by
  rw [transmitted]
  by_cases h : i = z
  · simp [h]
  rw [ite_eq_right (fun h' => h (Slot.unique h'.1.symm h'.2)),ite_eq_right h]

end Profile
end QG.Approximation
