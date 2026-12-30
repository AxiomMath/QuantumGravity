import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowNumberExt

/-! A diagonal input floor in every sector is an operator floor on the full Fock window. -/

noncomputable section

open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private wickVertexDyadic_observable_event_comp from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSector

/-- A diagonal floor for the fixed-sector comparators gives the same
floor for the full bounded window operators. The sharp energy clip and
number projections commute with the floor since all are events on the
original momentum lists. -/
theorem wickVertexDyadic_windowFloor_of_blocks {H : Hilbert} (S : Sectors H)
    (ħ D : ℝ) {X : Type} [MeasurableSpace X] (A : ShellObservable X) {p : Set X}
    (hp : MeasurableSet p) (M N : Op H) :
    let E := (S.fock ħ).energy
    let Q := E.P (Iic D)
    let Z := (A.spectral S).P p
    (∀ a b : ℕ, ∃ T : Op H, T.comp Z = 0 ∧
      (countNumberSector S a).comp ((M-N).comp (countNumberSector S b)) =
      (countNumberSector S a).comp ((Q.comp (T.comp Q)).comp (countNumberSector S b))) →
    (M-N).comp Z = 0 := by
  intro E Q Z h
  let P (n : ℕ) := countNumberSector S n
  have hQZ : Q.comp Z = Z.comp Q :=
    wickVertexDyadic_observable_event_comp S (ShellObservable.charge ħ) A
      (measurable_fst measurableSet_Iic) hp
  have hPZ (b : ℕ) : Z.comp (P b) = (P b).comp Z :=
    wickVertexDyadic_observable_event_comp S A ShellObservable.number hp (measurableSet_singleton _)
  apply wickVertexDyadic_numberExt S
  intro a b
  obtain ⟨T, hT, hBlock⟩ := h a b
  have h₁ : (P a).comp (((M-N).comp Z).comp (P b)) =
      ((P a).comp ((M-N).comp (P b))).comp Z := by
    rw [ContinuousLinearMap.comp_assoc (M-N) Z, hPZ,
      ← ContinuousLinearMap.comp_assoc (M-N), ← ContinuousLinearMap.comp_assoc (P a)]
  have h₂ : ((Q.comp (T.comp Q)).comp (P b)).comp Z = 0 := by
    rw [ContinuousLinearMap.comp_assoc, ← hPZ,
      ← ContinuousLinearMap.comp_assoc (Q.comp (T.comp Q)),
      ContinuousLinearMap.comp_assoc Q, ContinuousLinearMap.comp_assoc T,
      hQZ, ← ContinuousLinearMap.comp_assoc T, hT,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
  rw [h₁, hBlock, ContinuousLinearMap.comp_assoc, h₂, ContinuousLinearMap.comp_zero]

end QG.Scalar.Fields
