import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectedCompression
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicProjectionOrder
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowNumberExt

/-! The adjacent-number band of the physical signed shell. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock

/-- The exact signed, Haar-projected and twice averaged window has only
the original adjacent number blocks of the Wick contact. -/
theorem wickVertexDyadic_projectedWindow_nonadjacent {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) (ρ : ℝ → ℝ) (s ℓ : ℝ)
    (I : Finset (WickVertexShellCell N)) {H : Hilbert} (S : Sectors H)
    (cap : ℕ) (F : ℕ → ℝ) (D wE wSq : ℝ) (U : Op H)
    (hU : ∀ u v, ⟪u, U v⟫_ℂ = wickVertexDyadic_windowForm C c R ρ s ℓ I S cap F D u v)
    {a b : ℕ} (h : ¬∃ m : ℕ, (a = 2+m ∧ b = 1+m) ∨ (a = 1+m ∧ b = 2+m)) :
    (countNumberSector S a).comp
      ((wickVertexDyadic_projectedShell S c.hbar wE wSq (U + U.adjoint)).comp
        (countNumberSector S b)) = 0 := by
  have hNum (X : Op H) :
      (countNumberSector S a).comp ((wickVertexDyadic_physicalSymmetry S X).comp
        (countNumberSector S b)) =
        wickVertexDyadic_physicalSymmetry S
          ((countNumberSector S a).comp (X.comp (countNumberSector S b))) :=
    wickVertexDyadic_physicalSymmetry_compression S ShellObservable.number ShellObservable.number
      (measurableSet_singleton (a : ℝ)) (measurableSet_singleton (b : ℝ))
      (fun _ _ _ _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl) X
  rw [wickVertexDyadic_projectedShell_averageOrder, hNum]
  rw [wickVertexDyadic_windowNonadjacent C c R ρ s ℓ I S cap F D wE wSq U hU h]
  have hZero : ‖wickVertexDyadic_physicalSymmetry S (0 : Op H)‖ ≤ 0 := by
    simpa only [wickVertexDyadic_physicalSymmetry, norm_zero, mul_zero] using wickVertexDyadic_symmetryProjection_norm S _ _ _ (0 : Op H)
  exact norm_le_zero_iff.mp hZero

end QG.Scalar.Fields
