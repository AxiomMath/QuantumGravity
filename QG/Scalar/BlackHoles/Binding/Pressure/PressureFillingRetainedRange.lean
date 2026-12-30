import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior

/-! Volume V, filling a kinetic window. The retained subspace for the positive threshold
includes the boundary eigenspace. The original operator is invertible there with
reciprocal-threshold operator norm. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingRetainedRange

variable {H I : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Span of exactly the retained Hilbert eigenmodes. -/
def retained (b : HilbertBasis I ℂ H) (keep : Finset I) : Submodule ℂ H :=
  Submodule.span ℂ (keep.image b : Set H)

instance (b : HilbertBasis I ℂ H) (keep : Finset I) :
    FiniteDimensional ℂ (retained b keep) :=
  FiniteDimensional.span_of_finite ℂ (keep.image b).finite_toSet

private def retainedBasis (b : HilbertBasis I ℂ H) (keep : Finset I) :
    OrthonormalBasis keep ℂ (retained b keep) :=
  OrthonormalBasis.span b.orthonormal keep

/-- The projection counts retained modes with their multiplicities. -/
theorem finrank_retained (b : HilbertBasis I ℂ H) (keep : Finset I) :
    Module.finrank ℂ (retained b keep) = keep.card := by
  rw [Module.finrank_eq_card_basis (retainedBasis b keep).toBasis, Fintype.card_coe]

/-- The rank of the ambient orthogonal projection is exactly the count
returned by the threshold supplier. -/
theorem finrank_starProjection (b : HilbertBasis I ℂ H) (keep : Finset I) :
    Module.finrank ℂ (retained b keep).starProjection.range = keep.card := by
  rw [Submodule.range_starProjection, finrank_retained]

/-- The orthogonal projection is the finite sum of the eigenmode projections
on the original Hilbert space. -/
theorem starProjection_retained (b : HilbertBasis I ℂ H) (keep : Finset I) :
    (retained b keep).starProjection =
      ∑ i ∈ keep, InnerProductSpace.rankOne ℂ (b i) (b i) := by
  let d := retainedBasis b keep
  rw [d.starProjection_eq_sum_rankOne, ← Finset.sum_coe_sort keep]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (d i : H) = b i from OrthonormalBasis.span_apply b.orthonormal keep i]

/-- Membership in the original closed lower-threshold set determines the
projection on every eigenvector. -/
theorem starProjection_apply_eigenvector (b : HilbertBasis I ℂ H) (w : I → ℝ)
    (keep : Finset I) {θ : ℝ} (hKeep : ∀ i, i ∈ keep ↔ θ ≤ w i) (i : I) :
    (retained b keep).starProjection (b i) = if θ ≤ w i then b i else 0 := by
  rw [starProjection_retained]
  simp only [sum_apply, InnerProductSpace.rankOne_apply]
  simp [orthonormal_iff_ite.mp b.orthonormal, ← hKeep i]

/-- The original Gram operator restricts to a continuous linear equivalence on
the retained range. Its inverse has operator norm at most the reciprocal of
the threshold, including when the retained range is zero. -/
theorem restricted_inverse (b : HilbertBasis I ℂ H) (A : H →L[ℂ] H) (w : I → ℝ)
    (keep : Finset I) {θ : ℝ} (hθ : 0 < θ)
    (hEigen : ∀ i, A (b i) = (w i : ℂ) • b i)
    (hKeep : ∀ i, i ∈ keep ↔ θ ≤ w i) :
    ∃ e : retained b keep ≃L[ℂ] retained b keep,
      (∀ x, (e x : H) = A x) ∧ ‖e.symm.toContinuousLinearMap‖ ≤ θ⁻¹ := by
  let S := retained b keep
  let d := retainedBasis b keep
  have hd (i : keep) : (d i : H) = b i := OrthonormalBasis.span_apply b.orthonormal keep i
  have hInv : ∀ x ∈ S, A x ∈ S := by
    have hle : S ≤ S.comap A.toLinearMap := by
      apply Submodule.span_le.mpr
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      change A (b i) ∈ S
      rw [hEigen]
      exact S.smul_mem _ (Submodule.subset_span (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
    exact fun x hx => hle hx
  let R : S →L[ℂ] S := A.restrict hInv
  have hDiag (i : keep) : R (d i) = (w i : ℂ) • d i := by
    apply Subtype.ext
    change A (d i : H) = (w i : ℂ) • (d i : H)
    rw [hd, hEigen]
  have hCoeff (x : S) (i : keep) :
      ⟪d i, R x⟫_ℂ = (w i : ℂ) * ⟪d i, x⟫_ℂ := by
    nth_rw 1 [← d.sum_repr' x]
    simp only [map_sum, map_smul, hDiag, smul_smul]
    rw [d.orthonormal.inner_right_sum _ (Finset.mem_univ i), mul_comm]
  have lower (x : S) : θ * ‖x‖ ≤ ‖R x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, ← d.sum_sq_norm_inner_right x, ← d.sum_sq_norm_inner_right (R x),
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := (hKeep i).mp i.property
    have hw : 0 ≤ w i := hθ.le.trans hi
    rw [hCoeff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, mul_pow]
    exact mul_le_mul_of_nonneg_right (by gcongr) (sq_nonneg _)
  have hInj : Function.Injective R.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : R x = 0 := hx
    have h := lower x
    rw [hx', norm_zero] at h
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h hθ) (norm_nonneg _))
  let e := (LinearEquiv.ofInjectiveEndo R.toLinearMap hInj).toContinuousLinearEquiv
  refine ⟨e, fun x => rfl, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hθ.le) ?_⟩
  intro y
  have h := lower (e.symm y)
  change θ * ‖e.symm y‖ ≤ ‖e (e.symm y)‖ at h
  rw [e.apply_symm_apply] at h
  change ‖e.symm y‖ ≤ θ⁻¹ * ‖y‖
  exact (le_inv_mul_iff₀ hθ).mpr (by simpa only [mul_comm] using h)

end QG.Scalar.Binding.PressureFillingRetainedRange
