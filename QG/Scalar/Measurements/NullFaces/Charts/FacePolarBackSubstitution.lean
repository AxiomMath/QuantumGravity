import QG.Scalar.Measurements.NullFaces.Charts.FacePolarDeterminant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The inverse of the high polar readout and the orthogonal principal
matrix of the two-component characteristic equation. -/

noncomputable section

open QG.ScalarModel QG.Canonical.Null Matrix
open QG.ScalarModel.Null (Duo Block2 dot2 polarA)
open scoped Matrix

namespace QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
variable {b : ℝ} {z : Label}

/-- The symmetric part of the literal polar momentum matrix is the
Gram of the two literal gauge columns. -/
theorem facePolarM_add_transpose (D : Diamond e b z) (a r : ℝ) :
    polarM D a r + (polarM D a r)ᵀ =
      2 • ((polarB D a r)ᵀ * polarB D a r) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [polarM,polarB,dot2,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

/-- The exact polar back-substitution and its principal matrix, as in
Volume III `sp:III:char-backpolar`. -/
def facePolarP (M B : Block2) : Block2 := -(2 • (Mᵀ)⁻¹ * Bᵀ)

def facePolarO (M B : Block2) : Block2 := 1 + B * facePolarP M B

private theorem facePolarO_data (M B : Block2) (hM : IsUnit M.det)
    (hGram : M + Mᵀ = 2 • (Bᵀ * B)) :
    Mᵀ * facePolarP M B = -(2 • Bᵀ) ∧
    M * facePolarP M B = 2 • (Bᵀ * facePolarO M B) ∧
    (facePolarO M B)ᵀ * facePolarO M B = 1 := by
  let P := facePolarP M B
  let O := facePolarO M B
  have hMt : IsUnit Mᵀ.det := by simpa using hM
  have hPM : Mᵀ * P = -(2 • Bᵀ) := by
    change Mᵀ * (-(2 • (Mᵀ)⁻¹ * Bᵀ)) = -(2 • Bᵀ)
    calc
      _ = -(2 • ((Mᵀ * (Mᵀ)⁻¹) * Bᵀ)) := by noncomm_ring
      _ = _ := by rw [mul_nonsing_inv _ hMt,one_mul]
  have hAdj : Pᵀ * M = -(2 • B) := by
    have h := congrArg Matrix.transpose hPM
    rw [transpose_mul,transpose_transpose,transpose_neg,two_nsmul,transpose_add,
      transpose_transpose] at h
    rwa [two_nsmul]
  have hBack : M * P = 2 • (Bᵀ * O) := by
    calc
      M * P = (M + Mᵀ) * P - Mᵀ * P := by noncomm_ring
      _ = (2 • (Bᵀ * B)) * P + 2 • Bᵀ := by rw [hGram,hPM,sub_neg_eq_add]
      _ = _ := by simp only [O,facePolarO,← show P = facePolarP M B from rfl]; noncomm_ring
  have hCancel : (2 : ℕ) • (Pᵀ * (Bᵀ * B) * P) =
      -(2 • (B * P)) - 2 • (Pᵀ * Bᵀ) := by
    calc
      _ = Pᵀ * (M + Mᵀ) * P := by rw [hGram]; noncomm_ring
      _ = (Pᵀ * M) * P + Pᵀ * (Mᵀ * P) := by noncomm_ring
      _ = _ := by rw [hAdj,hPM]; noncomm_ring
  have hOrtho : Oᵀ * O = 1 := by
    let Q := Oᵀ * O - 1
    have hQ : (2 : ℕ) • Q = 0 := by
      calc
        _ = 2 • (B * P) + 2 • (Pᵀ * Bᵀ) + 2 • (Pᵀ * (Bᵀ * B) * P) := by
          dsimp only [Q,O,facePolarO,← show P = facePolarP M B from rfl]
          rw [transpose_add, transpose_one, transpose_mul]
          noncomm_ring
        _ = _ := by rw [hCancel]; abel
    have hz : Q = 0 := by
      ext i j
      have hh := congrFun (congrFun hQ i) j
      simp only [Matrix.smul_apply,Matrix.zero_apply,nsmul_eq_mul,Nat.cast_ofNat] at hh
      simpa only [Matrix.zero_apply] using (show Q i j = 0 by linarith)
    exact sub_eq_zero.mp hz
  exact ⟨hPM,hBack,hOrtho⟩

/-- The original high-mode momentum matrix is invertible at each
positive cut of a strict face. -/
theorem facePolarDet_pos_of_strict (D : Diamond e b z) {C : ℝ} {positive : Bool}
    (hStrict : Strict D C positive) {r : ℝ} (hr : r ∈ Set.Ioc 0 D.rim)
    (j : QG.ScalarModel.Null.ModeIndex) (hj : 2 ≤ j.degree) :
    0 < (polarM D (QG.ScalarModel.Null.angular j) r).det := by
  let a := QG.ScalarModel.Null.angular j
  have hdeg : (2 : ℝ) ≤ j.degree := by exact_mod_cast hj
  have ha : 2 < a := by
    dsimp [a,QG.ScalarModel.Null.angular]
    nlinarith [mul_nonneg (sub_nonneg.mpr hdeg) (show 0 ≤ (j.degree : ℝ) + 3 by positivity)]
  have hA : 0 < polarA c a := Real.sqrt_pos.2
    (div_pos (mul_pos (by linarith) (sub_pos.mpr ha)) (QG.Geometry.gamma_pos c))
  exact (div_pos (mul_pos (pow_pos hA _) (pow_pos hr.1 _))
    (zero_lt_one.trans_le hStrict.1)).trans_le ((hStrict.2 r hr).2 j hj).1

/-- At any positive cut with the checked strictness bound the original
polar matrix has the exact inverse identities. The principal transform
preserves the Euclidean norm at every angular degree at least two. -/
theorem facePolarBackSubstitution (D : Diamond e b z) {C : ℝ} {positive : Bool}
    (hStrict : Strict D C positive) {r : ℝ} (hr : r ∈ Set.Ioc 0 D.rim)
    (j : QG.ScalarModel.Null.ModeIndex) (hj : 2 ≤ j.degree) :
    let a := QG.ScalarModel.Null.angular j
    let M := polarM D a r
    let B := polarB D a r
    Mᵀ * facePolarP M B = -(2 • Bᵀ) ∧
    M * facePolarP M B = 2 • (Bᵀ * facePolarO M B) ∧
    (facePolarO M B)ᵀ * facePolarO M B = 1 := by
  intro a M B
  exact facePolarO_data M B (isUnit_iff_ne_zero.mpr
    (facePolarDet_pos_of_strict D hStrict hr j hj).ne') (facePolarM_add_transpose D a r)

end QG.Scalar.Laboratory
