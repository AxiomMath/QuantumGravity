import QG.Scalar.BlackHoles.Binding.Receipts.CapturePrivacy
import QG.Scalar.BlackHoles.Records.Memory.Inverse

/-! The coherent two-rail read on the number space of Volume IV (`sp:IV:axial-entrance`).
-/

noncomputable section

open scoped Classical InnerProductSpace
open QG.ScalarModel QG.Recognition QG.Scalar.Records QG.Canonical.NumberRails
open QG.Scalar.Binding.CapturePrivacy

namespace QG.Scalar.Binding.AxialNumberReadout

private theorem basis_inner (a b : Pattern) :
    ⟪basis a, basis b⟫_ℂ = if a = b then 1 else 0 := by
  unfold basis
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : a = b
  · subst b
    simp
  · simp [h]

/-- The adjoint of the number encoding returns the qubit letter on each number pattern. -/
theorem encodeIso_adjoint_basis (a : Pattern) :
    encodeIso.toContinuousLinearMap.adjoint (basis a) = letter a := by
  by_cases ha : a ∈ Set.range occupied
  · obtain ⟨i, rfl⟩ := ha
    rw [letter_occupied, ← encodeIso_ket, adjointIso]
  · rw [letter_other ha]
    apply ext_inner_left ℂ
    intro x
    rw [inner_zero_right, ContinuousLinearMap.adjoint_inner_right]
    change ⟪encodeIso x, basis a⟫_ℂ = 0
    rw [encodeIso_apply, encode, sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : occupied i ≠ a := fun h => ha ⟨i, h⟩
    rw [inner_smul_left, basis_inner, ite_eq_right hi, mul_zero]

private theorem complement_basis (a : Pattern) :
    (1 - projector encodeIso) (basis a) =
      if a ∈ Set.range occupied then 0 else basis a := by
  change basis a - encodeIso (encodeIso.toContinuousLinearMap.adjoint (basis a)) = _
  rw [encodeIso_adjoint_basis]
  by_cases ha : a ∈ Set.range occupied
  · obtain ⟨i, rfl⟩ := ha
    rw [ite_eq_left ⟨i, rfl⟩, letter_occupied, encodeIso_ket, sub_self]
  · rw [ite_eq_right ha, letter_other ha, map_zero, sub_zero]

private theorem readout_columns (τ : State Qubit) (a b : Pattern) (X : Op Qubit) :
    ⟪basis a, (inverseChannel encodeIso τ).pull X (basis b)⟫_ℂ =
      ⟪letter a, X (letter b)⟫_ℂ +
        if a = b ∧ a ∉ Set.range occupied then τ.read X else 0 := by
  rw [inverseChannel_pull, add_apply, inner_add_right]
  have hinclude : includeOp encodeIso X (basis b) =
      encodeIso (X (encodeIso.toContinuousLinearMap.adjoint (basis b))) := rfl
  have hrail : ⟪basis a, encodeIso (X (letter b))⟫_ℂ = ⟪letter a, X (letter b)⟫_ℂ := by
    rw [← encodeIso_adjoint_basis a]
    exact (ContinuousLinearMap.adjoint_inner_left encodeIso.toContinuousLinearMap
      (X (letter b)) (basis a)).symm
  rw [hinclude, encodeIso_adjoint_basis b, hrail, smul_apply, inner_smul_right,
    complement_basis]
  by_cases hb : b ∈ Set.range occupied
  · have htest : ¬ (a = b ∧ a ∉ Set.range occupied) := fun h => h.2 (h.1.symm ▸ hb)
    rw [ite_eq_left hb, ite_eq_right htest, inner_zero_right, mul_zero]
  · rw [ite_eq_right hb, basis_inner]
    by_cases hab : a = b
    · subst a
      simp [hb]
    · simp [hab]

/-- The normal channel reads 10 and 01 coherently and prepares the fixed qubit
state `|0⟩⟨0|` on the complementary number patterns. -/
def readout : Readout where
  channel := inverseChannel encodeIso (stateAt (0 : Fin 2))
  default := stateAt (0 : Fin 2)
  columns := readout_columns _

/-- The bounded Heisenberg readout consists of the encoded qubit operator and
the default expectation on the orthogonal complement. -/
theorem readout_pull (X : Op Qubit) :
    readout.channel.pull X =
      includeOp encodeIso X + readout.default.read X • (1 - projector encodeIso) :=
  inverseChannel_pull _ _ _

/-- Distinct patterns have no cross term if either pattern is outside the two rails. -/
theorem readout_cross_eq_zero {a b : Pattern} (hab : a ≠ b)
    (h : a ∉ Set.range occupied ∨ b ∉ Set.range occupied) (X : Op Qubit) :
    ⟪basis a, readout.channel.pull X (basis b)⟫_ℂ = 0 := by
  rw [readout.columns, ite_eq_right (fun h => hab h.1), add_zero]
  rcases h with ha | hb
  · rw [letter_other ha, inner_zero_left]
  · rw [letter_other hb, map_zero, inner_zero_right]

end QG.Scalar.Binding.AxialNumberReadout
