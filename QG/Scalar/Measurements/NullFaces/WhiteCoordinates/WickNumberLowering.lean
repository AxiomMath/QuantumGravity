import QG.Oscillator.NumberScale
import QG.Spectral.Core

/-! Total-occupation control of all lowered legs of the Hermite core. -/

noncomputable section
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory
open ScalarModel Oscillator Spectral

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

theorem wick_weight_inner (a : Occupation n → ℝ) (p q : CorePoly n) :
    ⟪core hh U (weight hh U a p), core hh U q⟫_ℂ =
      ⟪core hh U p, core hh U (weight hh U a q)⟫_ℂ :=
  symmetricPair (Recognition.realSymmetric (basisSpectrum (occupationBasis hh U) a)
    measurable_id) (weight_graph hh U a p) (weight_graph hh U a q)

private theorem shifted_level {m : Occupation n} {i : Fin n} (hi : 0 < m i) :
    level (m - step i) = level m - 1 := by
  have he := tsub_add_cancel_of_le (step_le hi)
  have h := congrArg level he
  rw [level_add_step] at h
  omega

private theorem create_weight_annihilate (f : ℕ → ℝ) (i : Fin n) :
    (create hbar i * weight hh U (fun m => f (level m)) * annihilate hbar i) =
      weight hh U (fun m => (m i : ℝ) * f (level m - 1)) := by
  apply (polyBasis hh U).ext
  intro m
  simp only [polyBasis_apply, Module.End.mul_apply, weight_unitPoly]
  by_cases hi : m i = 0
  · simp [unitPoly_annihilate hh U, hi]
  have he := tsub_add_cancel_of_le (step_le (Nat.pos_of_ne_zero hi))
  have hm : (m - step i) i + 1 = m i := by
    simpa only [Pi.add_apply, step_self] using congrFun he i
  have hm' : ((m - step i) i : ℝ) + 1 = (m i : ℝ) := by exact_mod_cast hm
  rw [unitPoly_annihilate, map_smul, weight_unitPoly, map_smul, map_smul, unitPoly_create,
    shifted_level (Nat.pos_of_ne_zero hi), hm', he]
  simp only [smul_smul, ← Complex.ofReal_mul]
  congr 2
  rw [mul_left_comm, Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm]

private theorem sum_create_weight_annihilate (f : ℕ → ℝ) (p : CorePoly n) :
    ∑ i, create hbar i (weight hh U (fun m => f (level m)) (annihilate hbar i p)) =
      weight hh U (fun m => (level m : ℝ) * f (level m - 1)) p := by
  have he : (∑ i : Fin n, create hbar i * weight hh U (fun m => f (level m)) *
      annihilate hbar i) = weight hh U (fun m => (level m : ℝ) * f (level m - 1)) := by
    apply (polyBasis hh U).ext
    intro m
    simp only [LinearMap.sum_apply, create_weight_annihilate hh U, polyBasis_apply,
      weight_unitPoly, Complex.ofReal_mul]
    rw [← Finset.sum_smul, ← Finset.sum_mul]
    simp only [level, Nat.cast_sum, Complex.ofReal_sum]
  simpa only [LinearMap.sum_apply, Module.End.mul_apply] using LinearMap.congr_fun he p

theorem wick_weighted_lowering_sq (f : ℕ → ℝ) (p : CorePoly n) :
    ∑ i, ‖core hh U (weight hh U (fun m => f (level m)) (annihilate hbar i p))‖ ^ 2 =
      (⟪core hh U p, core hh U
        (weight hh U (fun m => (level m : ℝ) * f (level m - 1)^2) p)⟫_ℂ).re := by
  rw [← sum_create_weight_annihilate hh U (fun d => f d ^ 2) p, map_sum,
    inner_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← core_annihilate_inner]
  have hm (q : CorePoly n) :
      weight hh U (fun m => f (level m) ^ 2) q =
        weight hh U (fun m => f (level m)) (weight hh U (fun m => f (level m)) q) := by
    simp only [pow_two, weight_mul, Module.End.mul_apply]
  rw [hm, ← wick_weight_inner hh U, norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

private theorem lowering_sq (p : CorePoly n) :
    ∑ i, ‖core hh U (annihilate hbar i p)‖ ^ 2 =
      (⟪core hh U p, core hh U (weight hh U (fun m => level m) p)⟫_ℂ).re := by
  simpa only [weight_one, Module.End.one_apply, one_pow, mul_one] using
    wick_weighted_lowering_sq hh U (fun _ => 1) p

theorem wick_double_lowering_sq (p : CorePoly n) :
    ∑ i : Fin n × Fin n, ‖core hh U (annihilate hbar i.2 (annihilate hbar i.1 p))‖ ^ 2 ≤
      ‖core hh U (weight hh U (fun m => level m) p)‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp_rw [lowering_sq hh U, core_annihilate_inner, ← Complex.re_sum, ← inner_sum, ← map_sum,
    sum_create_weight_annihilate hh U (fun d => (d : ℝ)) p]
  rw [weight_form, weight_norm_sq]
  apply Finset.sum_le_sum
  intro m _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le (level m) 1) (Nat.cast_nonneg _)

end QG.Scalar.Laboratory
