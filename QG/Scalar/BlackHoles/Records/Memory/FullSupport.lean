import QG.Scalar.BlackHoles.Records.Memory.Occupied

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open QG.ScalarModel QG.ScalarModel.RecordTape QG.Recognition QG.Canonical.BodyLaunch

private def fullCutEquiv (P : Tape) : P.String ≃ CutString (P := P) Finset.univ where
  toFun := cut Finset.univ
  invFun s j := s ⟨j, Finset.mem_univ j⟩
  left_inv _ := rfl
  right_inv s := by
    funext j
    rfl

private def fullCutUnitary (P : Tape) : Unitary P.H (Register (CutString (P := P) Finset.univ)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (fullCutEquiv P)

private theorem fullCutUnitary_ket {P : Tape} (x : P.String) :
    fullCutUnitary P (ket x) = ket (cut Finset.univ x) := by
  simp only [fullCutUnitary, ket, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
    LinearIsometryEquiv.piLpCongrLeft_single]
  rfl

/-- Include the occupied full-cut labels in the original tape register. -/
def fullOccupiedIso {P : Tape} (s : Finset (CutString (P := P) Finset.univ)) :
    Iso (Register ↥s) P.H :=
  (fullCutUnitary P).symm.toLinearIsometry.comp (labelInclusion s)

theorem fullOccupiedIso_projector {P : Tape} {d : Marginals P} (C : CutRead P d)
    (s : Finset (CutString (P := P) Finset.univ)) :
    projector (fullOccupiedIso s) = occupiedEffect C Finset.univ s := by
  rw [fullOccupiedIso, projector_transport, LinearIsometryEquiv.symm_symm, labelInclusion_projector]
  apply op_ext_ket (ι := P.String)
  intro x y
  have hwhole : identical P (Finset.univ : P.Part)ᶜ x y := fun j hj =>
    (Finset.mem_compl.mp hj (Finset.mem_univ j)).elim
  have hact := C.action Finset.univ (occupiedProjection s) x y
  rw [ite_eq_left hwhole] at hact
  change ⟪ket x, sandwich (fullCutUnitary P).toLinearIsometry.toContinuousLinearMap
    (occupiedProjection s) (ket y)⟫_ℂ = _
  rw [sandwichEntry]
  change ⟪fullCutUnitary P (ket x), occupiedProjection s (fullCutUnitary P (ket y))⟫_ℂ = _
  rw [fullCutUnitary_ket, fullCutUnitary_ket]
  exact hact.symm

end QG.Scalar.Records
