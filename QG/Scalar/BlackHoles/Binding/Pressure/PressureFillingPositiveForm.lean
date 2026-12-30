import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingRetainedRange
import Mathlib.Analysis.InnerProductSpace.Trace

/-! The finite positive-form step of filling a kinetic window. An
averaged trace floor is converted to a uniform estimate on a subspace. -/

noncomputable section

open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingPositiveForm

open PressureFillingRetainedRange (retained finrank_retained)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

private theorem one_le_count {I : Type*} [Fintype I] (w : I → ℝ) {θ : ℝ}
    (hθ : 0 ≤ θ) (hUpper : ∀ i, w i ≤ 1)
    (hTrace : 2 * θ * Fintype.card I ≤ ∑ i, w i) :
    θ * Fintype.card I ≤ ((Finset.univ.filter fun i => θ ≤ w i).card : ℝ) := by
  have he (i : I) : w i ≤ θ + (if θ ≤ w i then 1 else 0) := by
    split_ifs with hi
    · linarith [hUpper i]
    · simpa only [add_zero] using le_of_not_ge hi
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  linarith

/-- A self-adjoint compression bounded above by one and with trace at
least twice the desired floor has a subspace of proportional dimension
on which the original quadratic form is above that floor. -/
theorem retain_positive_form (A : H →L[ℂ] H)
    (hA : A.toLinearMap.IsSymmetric) {θ : ℝ} (hθ : 0 < θ)
    (hUpper : ∀ u, (⟪u, A u⟫_ℂ).re ≤ ‖u‖ ^ 2)
    (hTrace : 2 * θ * Module.finrank ℂ H ≤ (LinearMap.trace ℂ H A.toLinearMap).re) :
    ∃ E : Submodule ℂ H,
      θ * Module.finrank ℂ H ≤ (Module.finrank ℂ E : ℝ) ∧
      ∀ u : E, θ * ‖u‖ ^ 2 ≤ (⟪(u : H), A (u : H)⟫_ℂ).re := by
  let b := hA.eigenvectorBasis (n := Module.finrank ℂ H) rfl
  let w := hA.eigenvalues (n := Module.finrank ℂ H) rfl
  let keep := Finset.univ.filter fun i => θ ≤ w i
  have hw (i : Fin (Module.finrank ℂ H)) : w i ≤ 1 := by
    have hEig := hA.apply_eigenvectorBasis (rfl : Module.finrank ℂ H = Module.finrank ℂ H) i
    change A (b i) = (w i : ℂ) • b i at hEig
    have hu := hUpper (b i)
    rw [hEig, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one i] at hu
    norm_num at hu ⊢
    exact hu
  have hTrace' : 2 * θ * Fintype.card (Fin (Module.finrank ℂ H)) ≤ ∑ i, w i := by
    rw [Fintype.card_fin]
    exact hTrace.trans_eq (hA.re_trace_eq_sum_eigenvalues
      (rfl : Module.finrank ℂ H = Module.finrank ℂ H))
  let E := retained b.toHilbertBasis keep
  refine ⟨E, ?_, ?_⟩
  · rw [finrank_retained]
    simpa only [Fintype.card_fin] using one_le_count w hθ.le hw hTrace'
  · have hDensity (u : H) : (⟪u, A u⟫_ℂ).re = ∑ i, w i * ‖⟪b i, u⟫_ℂ‖ ^ 2 := by
      rw [← b.sum_inner_mul_inner u (A u), Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h := hA.eigenvectorBasis_apply_self_apply rfl u i
      change b.repr (A u) i = (w i : ℂ) * b.repr u i at h
      simp only [b.repr_apply_apply] at h
      rw [h, mul_left_comm, ← inner_conj_symm u (b i), Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_re]
    intro u
    change θ * ‖(u : H)‖ ^ 2 ≤ _
    rw [hDensity, ← b.sum_sq_norm_inner_right (u : H), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : θ ≤ w i
    · exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
    · have hker : E ≤ (innerSL ℂ (b i)).ker := by
        apply Submodule.span_le.mpr
        intro v hv
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        change ⟪b i, b.toHilbertBasis j⟫_ℂ = 0
        rw [OrthonormalBasis.coe_toHilbertBasis]
        exact b.orthonormal.inner_eq_zero (fun hij => hi (hij.symm ▸ (Finset.mem_filter.mp hj).2))
      have hz : ⟪b i, (u : H)⟫_ℂ = 0 := hker u.property
      simp [hz]

variable {K L M : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  [NormedAddCommGroup M] [InnerProductSpace ℂ M] [CompleteSpace M]

/-- The finite compression of the window mass minus scaled energy and
momentum deviations. Each term is the Gram of the same filtered columns
after its indicated graph reading. -/
def kineticForm (F : H →L[ℂ] K) (D : H →L[ℂ] L) (P : H →L[ℂ] M) (ε : ℝ) :
    H →L[ℂ] H :=
  F.adjoint.comp F - (ε : ℂ) • (D.adjoint.comp D + P.adjoint.comp P)

theorem kineticForm_apply (F : H →L[ℂ] K) (D : H →L[ℂ] L) (P : H →L[ℂ] M)
    (ε : ℝ) (u : H) :
    (⟪u, kineticForm F D P ε u⟫_ℂ).re = ‖F u‖ ^ 2 - ε * (‖D u‖ ^ 2 + ‖P u‖ ^ 2) := by
  simp only [kineticForm, sub_apply, smul_apply, add_apply,
    inner_sub_right, inner_smul_right, inner_add_right, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K]
  norm_num [pow_two, Complex.mul_re, RCLike.ofReal_eq_complex_ofReal]

private theorem kineticForm_symmetric (F : H →L[ℂ] K) (D : H →L[ℂ] L) (P : H →L[ℂ] M)
    (ε : ℝ) : (kineticForm F D P ε).toLinearMap.IsSymmetric := by
  rw [← ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, ContinuousLinearMap.isSelfAdjoint_iff']
  have hε : star (ε : ℂ) = (ε : ℂ) := Complex.conj_ofReal ε
  simp only [kineticForm, map_sub, map_smulₛₗ, map_add, starRingEnd_apply, hε,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

/-- A positive trace floor yields a physical filtered range of
proportional dimension. Pullback to the original coefficients costs
at most the reciprocal square root of the threshold. The two graph
readings are simultaneously bounded by the same normalized norm. -/
theorem kineticForm_retains (F : H →L[ℂ] K) (D : H →L[ℂ] L) (P : H →L[ℂ] M)
    (hF : ‖F‖ ≤ 1) {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ)
    (hTrace : 2 * θ * Module.finrank ℂ H ≤
      (LinearMap.trace ℂ H (kineticForm F D P ε).toLinearMap).re) :
    ∃ (E : Submodule ℂ H) (S : Submodule ℂ K) (R : S ≃L[ℂ] E),
      θ * Module.finrank ℂ H ≤ (Module.finrank ℂ S : ℝ) ∧
      (∀ v : S, F (R v : H) = (v : K)) ∧
      ‖R.toContinuousLinearMap‖ ≤ (Real.sqrt θ)⁻¹ ∧
      ∀ v : S, ‖D (R v : H)‖ ^ 2 + ‖P (R v : H)‖ ^ 2 ≤ ε⁻¹ * ‖v‖ ^ 2 := by
  have hUpper (u : H) : (⟪u, kineticForm F D P ε u⟫_ℂ).re ≤ ‖u‖ ^ 2 := by
    rw [kineticForm_apply]
    have hu := F.le_of_opNorm_le hF u
    rw [one_mul] at hu
    exact (sub_le_self _ (by positivity)).trans (pow_le_pow_left₀ (norm_nonneg _) hu _)
  obtain ⟨E, hRank, hForm⟩ := retain_positive_form (kineticForm F D P ε)
    (kineticForm_symmetric F D P ε) hθ hUpper hTrace
  have hForm' (u : E) : θ * ‖u‖ ^ 2 + ε * (‖D (u : H)‖ ^ 2 + ‖P (u : H)‖ ^ 2) ≤
      ‖F (u : H)‖ ^ 2 := by
    have h := hForm u
    rw [kineticForm_apply] at h
    linarith
  have hLower (u : E) : Real.sqrt θ * ‖u‖ ≤ ‖F (u : H)‖ := by
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow, Real.sq_sqrt hθ.le]
    exact (le_add_of_nonneg_right (by positivity)).trans (hForm' u)
  let G := F.comp E.subtypeL
  have hG : Function.Injective G.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro u hu
    change F (u : H) = 0 at hu
    have h := hLower u
    rw [hu, norm_zero] at h
    have h₀ : 0 < Real.sqrt θ := Real.sqrt_pos_of_pos hθ
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h h₀) (norm_nonneg _))
  let S := G.toLinearMap.range
  let Q : E ≃L[ℂ] S := (LinearEquiv.ofInjective G.toLinearMap hG).toContinuousLinearEquiv
  have hQ (v : S) : F (Q.symm v : H) = (v : K) := congrArg Subtype.val (Q.apply_symm_apply v)
  refine ⟨E, S, Q.symm, ?_, hQ, ?_, ?_⟩
  · rwa [← Q.toLinearEquiv.finrank_eq]
  · apply Q.symm.toContinuousLinearMap.opNorm_le_bound (by positivity)
    intro v
    have h := hLower (Q.symm v)
    rw [hQ] at h
    change ‖Q.symm v‖ ≤ (Real.sqrt θ)⁻¹ * ‖(v : K)‖
    exact (le_inv_mul_iff₀ (Real.sqrt_pos_of_pos hθ)).mpr (by simpa only [mul_comm] using h)
  · intro v
    have h := hForm' (Q.symm v)
    rw [hQ] at h
    change _ ≤ ε⁻¹ * ‖(v : K)‖ ^ 2
    exact (le_inv_mul_iff₀ hε).mpr (by
      linarith only [h, mul_nonneg hθ.le (sq_nonneg ‖Q.symm v‖)])

end QG.Scalar.Binding.PressureFillingPositiveForm
