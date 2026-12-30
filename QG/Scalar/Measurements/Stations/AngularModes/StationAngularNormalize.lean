import Mathlib.Analysis.Matrix.PosDef

/-! Common normalization of a coercive real angular Gram matrix. -/

noncomputable section

open Matrix
open scoped BigOperators Matrix

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- A coercive symmetric Gram matrix admits a normalization by congruence, with the
coefficient bound given by the original coercivity constant. -/
theorem stationAngularNormalize {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (hG : Gᵀ = G) {c : ℝ} (hc : 0 < c)
    (h : ∀ a : ι → ℝ, c * (∑ i, (a i)^2) ≤ ∑ i, a i * G.mulVec a i) :
    ∃ R : Matrix ι ι ℝ, Rᵀ * G * R = 1 ∧
      ∀ a : ι → ℝ, c * (∑ i, (R.mulVec a i)^2) ≤ ∑ i, (a i)^2 := by
  have hPos : G.PosDef := by
    refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hG
    · intro a ha
      obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
      have hNorm : 0 < ∑ k, (a k)^2 :=
        Finset.sum_pos' (fun k _ => sq_nonneg (a k))
          ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
      simpa only [star_trivial, dotProduct] using (mul_pos hc hNorm).trans_le (h a)

  let Q : Matrix ι ι ℝ := hPos.isHermitian.eigenvectorUnitary
  let e := hPos.isHermitian.eigenvalues
  let s : ι → ℝ := fun i => (Real.sqrt (e i))⁻¹
  have hDiag : Qᵀ * G * Q = diagonal e := by
    simpa only [Unitary.conjStarAlgAut_star_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp, Q, e]
      using hPos.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have hScale : diagonal s * diagonal e * diagonal s = 1 := by
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    apply congrArg diagonal
    funext i
    have he : 0 < e i := hPos.eigenvalues_pos i
    have hs : Real.sqrt (e i) ≠ 0 := (Real.sqrt_pos.2 he).ne'
    change (Real.sqrt (e i))⁻¹ * e i * (Real.sqrt (e i))⁻¹ = 1
    field_simp [hs]
    nlinarith only [Real.sq_sqrt he.le]
  let R := Q * diagonal s
  have hR : Rᵀ * G * R = 1 := by
    calc
      Rᵀ * G * R = diagonal s * (Qᵀ * G * Q) * diagonal s := by
        simp only [R, transpose_mul, diagonal_transpose, mul_assoc]
      _ = 1 := by rw [hDiag, hScale]
  refine ⟨R, hR, ?_⟩
  intro a
  calc
    _ ≤ (R *ᵥ a) ⬝ᵥ (G *ᵥ (R *ᵥ a)) := h (R *ᵥ a)
    _ = a ⬝ᵥ (Rᵀ *ᵥ (G *ᵥ (R *ᵥ a))) := by
      rw [dotProduct_transpose_mulVec]
      exact dotProduct_comm _ _
    _ = ∑ i, (a i)^2 := by
      simp only [mulVec_mulVec, ← mul_assoc, hR, one_mulVec, dotProduct, pow_two]

end QG.Scalar.Measurements.Stations
