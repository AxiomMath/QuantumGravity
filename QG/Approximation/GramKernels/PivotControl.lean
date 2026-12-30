import QG.Approximation.GramKernels.OrthoStep

/-! Uniform normalization and subtraction bounds from the empty-word entries of the same Gram test. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {H F : Hilbert} {j k : ℕ} {L : LabelLists} {A : Snapshot H}
    {v : Fin k → H.E} {B : Snapshot F} {f : Fin k → F.E} {δ : ℝ}

theorem control_inverse {a : ℝ} (ha : 0 ≤ a) (hd : δ ≤ 1/2) (he : |a^2-1| ≤ δ) :
    0 < a ∧ ‖(a:ℂ)⁻¹‖ ≤ 2 ∧ ‖(a:ℂ)⁻¹ - 1‖ ≤ 2*δ := by
  obtain ⟨hl,hu⟩ := abs_le.mp he
  have hb : 1/2 ≤ a := by nlinarith
  have hp : 0 < a := by linarith
  have hi : a⁻¹ ≤ 2 := (inv_le_comm₀ hp (by norm_num)).mpr (by norm_num; linarith)
  have hn : ‖(a:ℂ)⁻¹‖ ≤ 2 := by rwa [norm_inv,Complex.norm_real,Real.norm_of_nonneg ha]
  refine ⟨hp,hn,?_⟩
  have hac := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [show (a:ℂ)⁻¹ - 1 = (a:ℂ)⁻¹ * (1-a) by rw [mul_sub,mul_one,inv_mul_cancel₀ hac],
    norm_mul,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul hn (abs_le.mpr ⟨?_,?_⟩) (abs_nonneg _) (by norm_num)
  · nlinarith [sq_nonneg (a-1)]
  by_cases h : 1 ≤ a
  · linarith [(abs_nonneg _).trans he]
  nlinarith [mul_nonneg ha (sub_nonneg.mpr (le_of_not_ge h))]

theorem GramClose.pivot_norm (h : GramClose δ (table B f L j) (table A v L j))
    (ho : Orthonormal ℂ v) (hd : δ ≤ 1/2) (i : Fin k) :
    0 < ‖f i‖ ∧ ‖(‖f i‖:ℂ)⁻¹‖ ≤ 2 ∧ ‖(‖f i‖:ℂ)⁻¹ - 1‖ ≤ 2 * δ := by
  have he := h.empty i i
  rw [self_distance,ho.1 i,one_pow] at he
  exact control_inverse (norm_nonneg _) hd he

theorem GramClose.cross (h : GramClose δ (table B f L j) (table A v L j))
    (ho : Orthonormal ℂ v) {i t : Fin k} (hi : i ≠ t) : ‖⟪f i,f t⟫_ℂ‖ ≤ δ := by
  have he := h.empty i t
  rwa [ho.2 hi,dist_zero_right] at he

end QG.Approximation
