import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylTrace
import QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior

/-! A countable eigenbasis for the compact positive filling operator. -/

noncomputable section

open TopologicalSpace QG.ScalarModel
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingPositiveSpectrum

open private exists_compact_eigenbasis from QG.Scalar.BlackHoles.Binding.Pressure.PressureHardExterior

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H]

/-- A compact positive operator on a separable complex Hilbert carrier has a
countable Hilbert eigenbasis, including the nullspace, with real nonnegative
eigenvalues. -/
theorem exists_countable_compact_positive_eigenbasis (A : H →L[ℂ] H)
    (hCompact : IsCompactOperator A) (hPos : A.IsPositive) :
    ∃ (I : Type) (_ : Countable I) (basis : HilbertBasis I ℂ H) (w : I → ℝ),
      (∀ i, 0 ≤ w i) ∧ ∀ i, A (basis i) = (w i : ℂ) • basis i := by
  let X : Hilbert := { E := H }
  obtain ⟨I, basis, w, hEigen⟩ := exists_compact_eigenbasis (H := X) A hPos.isSelfAdjoint hCompact
  refine ⟨I, QG.Registration.countableBasisIndex basis, basis, w, ?_, hEigen⟩
  intro i
  have h := hPos.re_inner_nonneg_right (basis i)
  change 0 ≤ (⟪basis i, A (basis i)⟫_ℂ).re at h
  rw [hEigen, inner_smul_right, inner_self_eq_norm_sq_to_K, basis.orthonormal.norm_eq_one] at h
  simpa only [one_pow, RCLike.ofReal_one, mul_one, Complex.ofReal_re] using h

/-- Insert trace estimates available on countable Hilbert bases into the
actual compact positive eigenbasis. The finite set counts every basis vector
with eigenvalue at least the threshold, including multiplicities. -/
theorem threshold_count_of_compact_positive (A : H →L[ℂ] H)
    (hCompact : IsCompactOperator A) (hPos : A.IsPositive)
    {M θ K V₁ V₂ C₁ C₂ : ℝ} (hθ : 0 < θ) (hθM : θ < M) (hA : ‖A‖ ≤ M)
    (hTrace : ∀ {I : Type} [Countable I] (b : HilbertBasis I ℂ H),
      Summable (fun i => (⟪b i, A (b i)⟫_ℂ).re) ∧
      (∑' i, (⟪b i, A (b i)⟫_ℂ).re) ≤ V₁ * K ^ 3 + C₁ * K ^ 2 ∧
      V₂ * K ^ 3 - C₂ * K ^ 2 ≤ ∑' i, (⟪b i, A (A (b i))⟫_ℂ).re) :
    ∃ (I : Type) (_ : Countable I) (b : HilbertBasis I ℂ H) (w : I → ℝ) (keep : Finset I),
      (∀ i, 0 ≤ w i) ∧ (∀ i, A (b i) = (w i : ℂ) • b i) ∧
      (∀ i, i ∈ keep ↔ θ ≤ w i) ∧
      ((V₂ - θ * V₁) * K ^ 3 - (C₂ + θ * C₁) * K ^ 2) / (M * (M - θ)) ≤ (keep.card : ℝ) := by
  obtain ⟨I, hI, b, w, hw, hEigen⟩ := exists_countable_compact_positive_eigenbasis A hCompact hPos
  let : Countable I := hI
  obtain ⟨hSum, hFirst, hSecond⟩ := hTrace b
  obtain ⟨keep, hKeep, hCount⟩ := PressureFillingWeylTrace.threshold_count_of_positive_eigenbasis
    b A w hEigen hPos.re_inner_nonneg_right hθ hθM hA hSum hFirst hSecond
  exact ⟨I, hI, b, w, keep, hw, hEigen, hKeep, hCount⟩

end QG.Scalar.Binding.PressureFillingPositiveSpectrum
