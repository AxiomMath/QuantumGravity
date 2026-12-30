import QG.Scalar.BlackHoles.Records.Memory.JoinOldTrainMean

/-! Body sections of the same physical old-memory form. -/

noncomputable section
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape Witness Recognition
open Canonical.BH.Driven Canonical.BodyLaunch

variable {c : Constants} {x : Realized c} {field : ScalarModel.Field x} {J : ℝ}
variable {F : Barrier} {f : Factors x} {B : Canonical.BH.System field f J F}
variable {i : Bool} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : Canonical.BH.Occupation B}
variable {R : ℝ} {h : R ≥ A.first} {ε C δ : ℝ} {Q : Plan M A i h d ε C δ}
variable {r : Q.Settings}

/-- The coherent physical old-memory vector at one admitted body index. -/
def joinOldMemoryBodyColumn (V : Run Q r) (q : ℝ) (v : Letters.E)
    (j : Fin (D d R Q.start)) : V.line.guides.E :=
  ∑ l : Fin Q.load.old, Q.load.coeff v l j 0 • V.oldReceipt.memory q (V.inverse.oldInput (ket l))

/-- The centered memory form is a squared-form sum over actual admitted
body indices. Each body section keeps the coherent sum over old labels. -/
theorem joinOldMemoryForm_eq_bodyColumns (V : Run Q r) (q : ℝ)
    (T : Op (Register (CutString (joinOnlyPart Q)))) (v : Letters.E) :
    let S := joinOnlyPart Q
    let X := V.read.d.read S (isometry (V.occupiedRead.coords.layout S).symm.toLinearIsometry T)
    let P := (V.line.detector q).pull X
    joinOldMemoryForm V q T v = ∑ j : Fin (D d R Q.start),
      (⟪joinOldMemoryBodyColumn V q v j, P (joinOldMemoryBodyColumn V q v j)⟫_ℂ).re := by
  intro S X P
  let u (l : Fin Q.load.old) := V.oldReceipt.memory q (V.inverse.oldInput (ket l))
  let a (l : Fin Q.load.old) (j : Fin (D d R Q.start)) := Q.load.coeff v l j 0
  change (∑ l, ∑ k, (∑ j, a k j * conj (a l j)) * ⟪u l, P (u k)⟫_ℂ).re = _
  rw [← Complex.re_sum]
  apply congrArg Complex.re
  symm
  calc
    _ = ∑ j, ∑ l, ∑ k, (a k j * conj (a l j)) * ⟪u l, P (u k)⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro j _
      change ⟪∑ l, a l j • u l, P (∑ k, a k j • u k)⟫_ℂ = _
      simp only [map_sum, map_smul]
      rw [sum_inner]
      apply Finset.sum_congr rfl
      intro l _
      rw [inner_smul_left, inner_sum, Finset.mul_sum]
      simp only [inner_smul_right]
      apply Finset.sum_congr rfl
      intro k _
      change conj (a l j) * (a k j * ⟪u l, P (u k)⟫_ℂ) = _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm

end QG.Scalar.Records
