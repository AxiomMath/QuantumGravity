import QG.ScalarModel.BlackHoles.Axial
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Repair a finite-dimensional digit code after an orthogonal projection with a uniform
bound on the lost component. -/

noncomputable section

open QG.ScalarModel
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Binding.ProjectedDigitIsometry

variable {A H : Hilbert} [FiniteDimensional ℂ A.E]

/-- Normalize the projected code by the inverse square root of its Gram
operator. Every commuting continuous linear map that fixes the original
code pointwise also fixes the corrected code pointwise. -/
theorem repair_of_pointwise_loss (V : Iso A H) (P : Op H)
    (hP : IsStarProjection P) {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ < 1)
    (loss : ∀ v, ‖V v - P (V v)‖ ≤ δ * ‖v‖) :
    ∃ W : Iso A H,
      (∀ v, P (W v) = W v) ∧
      (∀ v, ‖W v - V v‖ ≤ (δ + (1 - Real.sqrt (1 - δ ^ 2))) * ‖v‖) ∧
      (∀ T : Op H, Commute T P → (∀ v, T (V v) = V v) → ∀ v, T (W v) = W v) := by
  classical
  let U := P.comp V.toContinuousLinearMap
  let G : A.E →ₗ[ℂ] A.E := (U.adjoint.comp U).toLinearMap
  have hG : G.IsSymmetric := by
    intro x y
    change ⟪U.adjoint (U x), y⟫_ℂ = ⟪x, U.adjoint (U y)⟫_ℂ
    rw [U.adjoint_inner_left, U.adjoint_inner_right]
  let b := hG.eigenvectorBasis rfl
  let eigenvalue := hG.eigenvalues rfl
  let s := fun i => Real.sqrt (eigenvalue i)
  have hU (v : A.E) : U v = P (V v) := rfl
  have hPfix (x : H.E) : P (P x) = P x :=
    congrArg (fun T : Op H => T x) hP.isIdempotentElem.eq
  have horth (x : H.E) : ⟪P x, x - P x⟫_ℂ = 0 := by
    have h := P.adjoint_inner_left (x - P x) x
    have hp : P.adjoint = P := hP.isSelfAdjoint
    rw [hp, map_sub, hPfix, sub_self, inner_zero_right] at h
    exact h
  have hsplit (v : A.E) : ‖v‖ ^ 2 = ‖U v‖ ^ 2 + ‖V v - P (V v)‖ ^ 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth (V v))
    rw [show P (V v) + (V v - P (V v)) = V v by abel, V.norm_map] at h
    simpa only [pow_two, hU] using h
  have heig (i : Fin (Module.finrank ℂ A.E)) : G (b i) = (eigenvalue i : ℂ) • b i :=
    hG.apply_eigenvectorBasis rfl i
  have hinner (i j : Fin (Module.finrank ℂ A.E)) :
      ⟪U (b i), U (b j)⟫_ℂ = (eigenvalue j : ℂ) * if i = j then 1 else 0 := by
    calc
      _ = ⟪b i, G (b j)⟫_ℂ := (ContinuousLinearMap.adjoint_inner_right U _ _).symm
      _ = _ := by rw [heig, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  have hsq (i : Fin (Module.finrank ℂ A.E)) : ‖U (b i)‖ ^ 2 = eigenvalue i := by
    have h := congrArg Complex.re (hinner i i)
    simp only [ite_true, mul_one, Complex.ofReal_re] at h
    exact (inner_self_eq_norm_sq (𝕜 := ℂ) (U (b i))).symm.trans h
  have hδsq : δ ^ 2 < 1 := by
    simpa using (sq_lt_sq₀ hδ zero_le_one).2 hδ₁
  have heigenvalue (i : Fin (Module.finrank ℂ A.E)) : 1 - δ ^ 2 ≤ eigenvalue i ∧ eigenvalue i ≤ 1 := by
    have h := hsplit (b i)
    rw [b.orthonormal.norm_eq_one i, one_pow, hsq] at h
    have hd : ‖V (b i) - P (V (b i))‖ ≤ δ := by
      simpa [b.orthonormal.norm_eq_one i] using loss (b i)
    have hdsq := (sq_le_sq₀ (norm_nonneg _) hδ).2 hd
    exact ⟨by linarith, by linarith [sq_nonneg ‖V (b i) - P (V (b i))‖]⟩
  have hspos (i : Fin (Module.finrank ℂ A.E)) : 0 < s i :=
    Real.sqrt_pos_of_pos ((sub_pos.mpr hδsq).trans_le (heigenvalue i).1)
  have hslow (i : Fin (Module.finrank ℂ A.E)) : Real.sqrt (1 - δ ^ 2) ≤ s i :=
    Real.sqrt_le_sqrt (heigenvalue i).1
  have hsup (i : Fin (Module.finrank ℂ A.E)) : s i ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (heigenvalue i).2
  have hUnorm (i : Fin (Module.finrank ℂ A.E)) : ‖U (b i)‖ = s i := by
    rw [← Real.sqrt_sq (norm_nonneg (U (b i))), hsq]
  let w := fun i => (s i : ℂ)⁻¹ • U (b i)
  have hw : Orthonormal ℂ w := by
    apply orthonormal_iff_ite.mpr
    intro i j
    by_cases hij : i = j
    · subst j
      have hn : ‖w i‖ = 1 := by
        rw [show w i = (s i : ℂ)⁻¹ • U (b i) from rfl, norm_smul, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (hspos i).le, hUnorm,
          inv_mul_cancel₀ (hspos i).ne']
      simp [inner_self_eq_norm_sq_to_K, hn]
    · simp [w, inner_smul_left, inner_smul_right, hinner, hij]
  let L := b.toBasis.constr ℂ w
  have hL (i : Fin (Module.finrank ℂ A.E)) : L (b i) = w i :=
    b.toBasis.constr_basis ℂ _ i
  have hLb : L ∘ b.toBasis = w := funext hL
  let W : Iso A H := L.isometryOfOrthonormal (v := b.toBasis) b.orthonormal (hLb.symm ▸ hw)
  have hW (i : Fin (Module.finrank ℂ A.E)) : W (b i) = w i := hL i
  have hscale (i : Fin (Module.finrank ℂ A.E)) : U (b i) = (s i : ℂ) • W (b i) := by
    rw [hW, show w i = (s i : ℂ)⁻¹ • U (b i) from rfl, smul_inv_smul₀]
    exact_mod_cast (hspos i).ne'
  have hfixed (T : Op H) (hT : ∀ i, T (U (b i)) = U (b i)) (v : A.E) :
      T (W v) = W v := by
    have he : T.toLinearMap.comp W.toLinearMap = W.toLinearMap := by
      apply b.toBasis.ext
      intro i
      change T (W (b i)) = W (b i)
      rw [hW]
      simp only [w, map_smul, hT]
    exact congrArg (fun M : A.E →ₗ[ℂ] H.E => M v) he
  have hnorm (v : A.E) : ‖W v - U v‖ ≤ (1 - Real.sqrt (1 - δ ^ 2)) * ‖v‖ := by
    let y : EuclideanSpace ℂ (Fin (Module.finrank ℂ A.E)) :=
      WithLp.toLp 2 (fun i => b.repr v i * ((1 - s i : ℝ) : ℂ))
    have hy (i : Fin (Module.finrank ℂ A.E)) :
        y i = b.repr v i * ((1 - s i : ℝ) : ℂ) := rfl
    have hd : W v - U v = W (b.repr.symm y) := by
      nth_rw 1 [← b.sum_repr v]
      nth_rw 2 [← b.sum_repr v]
      rw [← b.sum_repr_symm y, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_smul, hy, hscale, smul_smul, ← sub_smul, Complex.ofReal_sub,
        Complex.ofReal_one, mul_sub, mul_one]
    have hscalar (i : Fin (Module.finrank ℂ A.E)) :
        ‖((1 - s i : ℝ) : ℂ)‖ ≤ 1 - Real.sqrt (1 - δ ^ 2) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hsup i))]
      linarith [hslow i]
    have ht : 0 ≤ 1 - Real.sqrt (1 - δ ^ 2) := by
      have h := Real.sqrt_le_sqrt (show 1 - δ ^ 2 ≤ 1 by linarith [sq_nonneg δ])
      simpa only [Real.sqrt_one, sub_nonneg] using h
    rw [hd, W.norm_map, b.repr.symm.norm_map]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg ht (norm_nonneg _))).mp
    rw [mul_pow, ← b.repr.norm_map v, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [hy, norm_mul, mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) ht).2 (hscalar i)) (sq_nonneg _)
  refine ⟨W, hfixed P (fun i => hPfix (V (b i))), ?_, ?_⟩
  · intro v
    calc
      ‖W v - V v‖ = ‖(W v - U v) + (U v - V v)‖ := by abel_nf
      _ ≤ ‖W v - U v‖ + ‖U v - V v‖ := norm_add_le _ _
      _ ≤ (1 - Real.sqrt (1 - δ ^ 2)) * ‖v‖ + δ * ‖v‖ := by
        rw [hU, norm_sub_rev (P (V v)) (V v)]
        exact add_le_add (hnorm v) (loss v)
      _ = _ := by ring
  · intro T hTP hTV
    apply hfixed T
    intro i
    rw [hU, show T (P (V (b i))) = P (T (V (b i))) from
      congrArg (fun M : Op H => M (V (b i))) hTP.eq, hTV]

/-- Operator-norm entry point. The same repaired code lies in the projection
range, satisfies the canonical unit-ball distance, and preserves any
commuting fixed-space condition. -/
theorem repair (V : Iso A H) (P : Op H)
    (hP : IsStarProjection P) {δ : ℝ} (hδ₁ : δ < 1)
    (loss : ‖(1 - P).comp V.toContinuousLinearMap‖ ≤ δ) :
    ∃ W : Iso A H,
      (∀ v, P (W v) = W v) ∧
      ‖W.toContinuousLinearMap - V.toContinuousLinearMap‖ ≤ δ + (1 - Real.sqrt (1 - δ ^ 2)) ∧
      QG.ScalarModel.BH.opDistance W V (δ + (1 - Real.sqrt (1 - δ ^ 2))) ∧
      (∀ T : Op H, Commute T P → (∀ v, T (V v) = V v) → ∀ v, T (W v) = W v) := by
  have hδ := (norm_nonneg _).trans loss
  obtain ⟨W, hPW, hWV, hfix⟩ := repair_of_pointwise_loss V P hP hδ hδ₁ fun v =>
    (((1 - P).comp V.toContinuousLinearMap).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right loss (norm_nonneg v))
  have hbound : 0 ≤ δ + (1 - Real.sqrt (1 - δ ^ 2)) := by
    have h := Real.sqrt_le_sqrt (show 1 - δ ^ 2 ≤ 1 by linarith [sq_nonneg δ])
    rw [Real.sqrt_one] at h
    linarith
  refine ⟨W, hPW, ContinuousLinearMap.opNorm_le_bound _ hbound hWV, ?_, hfix⟩
  intro v hv
  exact (hWV v).trans (mul_le_of_le_one_right hbound hv)

/-- The sharper repair estimate also gives a linear bound in the lost norm. -/
theorem repair_bound_le_twice {δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    δ + (1 - Real.sqrt (1 - δ ^ 2)) ≤ 2 * δ := by
  have hs := Real.le_sqrt_self_iff.mpr (sub_le_self 1 (sq_nonneg δ))
  have hsq := mul_nonneg hδ (sub_nonneg.mpr hδ₁)
  nlinarith

end QG.Scalar.Binding.ProjectedDigitIsometry
