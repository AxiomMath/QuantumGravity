import QG.Scalar.Fields.Newton.Spin.NewtonSpinDegree
import QG.Scalar.Fields.Transfers.MovingOrderedGraph

/-! The paired matrix element of the collected spin polynomial. -/

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel QG.Spectral

set_option autoImplicit false

/-- In the matrix element of the collected polynomial, the inverse scale
cancels the scale on each leg and the remaining real weight commutes with
complex conjugation. -/
theorem newton_spin_matrix {H : Hilbert} (E : Spectrum H) (m n : ℕ)
    (T : ℕ → ℕ → Module.End ℂ (movingEnergyCore E)) (v : movingEnergyCore E) (w : H.E)
    (F G : ℕ → ℕ → ℂ) (z : ℂ) (L r : ℝ) (hL : 0 < L)
    (h : ∀ l k, ⟪w, (T l k v).val⟫_ℂ = (((L/r : ℝ) : ℂ)^(l+k)) * (F l k + conj (G l k)) * z) :
    let A (q : ℕ) := ∑ p ∈ newtonSpinDegree m n q, T p.1 p.2
    let Q (X : ℕ → ℕ → ℂ) := ∑ l ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
      ((r⁻¹ : ℝ) : ℂ)^(l+k) * X l k
    ⟪w, ((∑ q ∈ Finset.range (m + n + 1), ((L⁻¹ : ℝ) : ℂ)^q • A q) v).val⟫_ℂ =
      (Q F + conj (Q G)) * z := by
  intro A Q
  have hScale : ((L⁻¹ : ℝ) : ℂ) * ((L/r : ℝ) : ℂ) = ((r⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
  simp only [A, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
    Submodule.coe_smul, inner_sum, inner_smul_right]
  rw [newton_spin_collect m n ((L⁻¹ : ℝ) : ℂ) (fun l k => ⟪w, (T l k v).val⟫_ℂ)]
  calc
    _ = ∑ l ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (n + 1),
        ((r⁻¹ : ℝ) : ℂ)^(l+k) * (F l k + conj (G l k)) * z := by
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro k _
      rw [h, ← mul_assoc, ← mul_assoc, ← mul_pow, hScale]
    _ = _ := by
      simp only [Q, map_sum, map_mul, map_pow, Complex.conj_ofReal, mul_add, add_mul,
        Finset.sum_mul, Finset.sum_add_distrib]

end QG.Scalar.Fields
