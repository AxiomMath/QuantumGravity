import QG.Scalar.Measurements.NullFaces.Operators.FaceTensorCut
import QG.Boson.Removal.Bounded
import QG.Scalar.BlackHoles.Records.Memory.Tensor

/-! A Hilbert–Schmidt sum of system Wick rows against a collective auxiliary
lowering map, with the adjoint form for an auxiliary creation. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Recognition QG.Witness
open private faceSplit_right_mul from QG.Scalar.Measurements.NullFaces.Operators.FaceTensorCut

variable {H K Y : Hilbert} {ι : Type}

private theorem faceInner_sum_bound {V : Hilbert} (s : Finset ι) (a b : ι → V.E) :
    ‖∑ i ∈ s, ⟪a i,b i⟫_ℂ‖ ≤
      Real.sqrt (∑ i ∈ s, ‖a i‖ ^ 2) * Real.sqrt (∑ i ∈ s, ‖b i‖ ^ 2) := by
  calc
    _ ≤ ∑ i ∈ s, ‖⟪a i,b i⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ‖a i‖ * ‖b i‖ := Finset.sum_le_sum fun i _ => norm_inner_le_norm _ _
    _ ≤ _ := by
      simpa only [Real.sqrt_sq (norm_nonneg _)] using
        (Real.sum_sqrt_mul_sqrt_le s (fun i => sq_nonneg ‖a i‖) (fun i => sq_nonneg ‖b i‖))

private theorem faceSum_adjoint_self_norm (s : Finset ι) (A : ι → Op K)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ v, ∑ i ∈ s, ‖A i v‖ ^ 2 ≤ M ^ 2 * ‖v‖ ^ 2) :
    ‖∑ i ∈ s, (A i).adjoint * A i‖ ≤ M ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (sq_nonneg M)
  intro x y hx hy
  change (⟪(∑ i ∈ s, (A i).adjoint * A i) x,y⟫_ℂ).re ≤ _
  simp only [sum_apply, mul_apply_eq_comp, sum_inner, ContinuousLinearMap.adjoint_inner_left]
  apply (Complex.re_le_norm _).trans
  apply (faceInner_sum_bound s (fun i => A i x) (fun i => A i y)).trans
  have h₁ := Real.sqrt_le_sqrt (hA x)
  have h₂ := Real.sqrt_le_sqrt (hA y)
  simp only [hx, hy, one_pow, mul_one, Real.sqrt_sq hM] at h₁ h₂
  rw [pow_two]
  exact mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) hM

theorem faceSplit_lowering_column (J : Split H K Y) (s : Finset ι) (A : ι → Op K)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ v, ∑ i ∈ s, ‖A i v‖ ^ 2 ≤ M ^ 2 * ‖v‖ ^ 2)
    (v : Y.E) : ∑ i ∈ s, ‖J.right.pull (A i) v‖ ^ 2 ≤ M ^ 2 * ‖v‖ ^ 2 := by
  have h (i : ι) :
      ‖J.right.pull (A i) v‖ ^ 2 =
        (⟪v, J.right.pull ((A i).adjoint * A i) v⟫_ℂ).re := by
    rw [faceSplit_right_mul, pullAdjoint, mul_apply_eq_comp,
      ContinuousLinearMap.adjoint_inner_right, norm_sq_eq_re_inner (𝕜 := ℂ)]
    rfl
  simp_rw [h]
  rw [← Complex.re_sum, ← inner_sum, ← sum_apply, ← map_sum]
  calc
    _ ≤ ‖⟪v, J.right.pull (∑ i ∈ s, (A i).adjoint * A i) v⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ _ := by
      have hN := (pullNorm J.right.toOperation (∑ i ∈ s, (A i).adjoint * A i)).trans
        (faceSum_adjoint_self_norm s A hM hA)
      calc
        _ ≤ ‖v‖ * ‖J.right.pull (∑ i ∈ s, (A i).adjoint * A i) v‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * (M ^ 2 * ‖v‖) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact ((J.right.pull _).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right hN (norm_nonneg _))
        _ = _ := by ring

private theorem facePulledAdjoint_apply_norm (J : Split H K Y) (T : Op H)
    (v : Y.E) (hv : ‖v‖ = 1) : ‖(J.left.pull T).adjoint v‖ ≤ ‖T‖ := by
  let B : Op Y := J.left.pull T
  change ‖B.adjoint v‖ ≤ ‖T‖
  calc
    ‖B.adjoint v‖ ≤ ‖B.adjoint‖ * ‖v‖ := B.adjoint.le_opNorm v
    _ = ‖B‖ := by rw [hv, mul_one, ← ContinuousLinearMap.star_eq_adjoint, norm_star]
    _ ≤ ‖T‖ := pullNorm J.left.toOperation T

set_option maxHeartbeats 1000000 in
/-- The lowering product uses the left adjoint on the test vector and the
auxiliary lowering column on the input. The bound sums the system costs
in square norm, independently of the indexing family. -/
theorem faceCubicTensor_lowering_bound (J : Split H K Y) (s : Finset ι)
    (T : ι → Op H) (A : ι → Op K) (cost : ι → ℝ)
    (hT : ∀ i ∈ s, ‖T i‖ ≤ cost i)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ v, ∑ i ∈ s, ‖A i v‖ ^ 2 ≤ M ^ 2 * ‖v‖ ^ 2) :
    ‖∑ i ∈ s, J.left.pull (T i) * J.right.pull (A i)‖ ≤
      M * Real.sqrt (∑ i ∈ s, (cost i) ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le (by positivity)
  intro x y hx hy
  change (⟪(∑ i ∈ s, J.left.pull (T i) * J.right.pull (A i)) x,y⟫_ℂ).re ≤ _
  simp only [sum_apply, mul_apply_eq_comp, sum_inner]
  rw [show (∑ i ∈ s, ⟪J.left.pull (T i) (J.right.pull (A i) x), y⟫_ℂ) =
      ∑ i ∈ s, ⟪J.right.pull (A i) x, (J.left.pull (T i)).adjoint y⟫_ℂ from
    Finset.sum_congr rfl (fun i _ => (ContinuousLinearMap.adjoint_inner_right _ _ _).symm)]
  apply (Complex.re_le_norm _).trans
  apply (faceInner_sum_bound s (fun i => J.right.pull (A i) x)
    (fun i => (J.left.pull (T i)).adjoint y)).trans
  have h₁ := Real.sqrt_le_sqrt (faceSplit_lowering_column J s A hM hA x)
  simp only [hx, one_pow, mul_one, Real.sqrt_sq hM] at h₁
  have h₂ : (∑ i ∈ s, ‖(J.left.pull (T i)).adjoint y‖ ^ 2) ≤ ∑ i ∈ s, (cost i) ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (facePulledAdjoint_apply_norm J (T i) y hy).trans (hT i hi)
  exact mul_le_mul h₁ (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg _) hM

/-- Creation is estimated by taking the adjoint of the lowering product.
Only the auxiliary lowering column is needed, even for arbitrarily many modes. -/
theorem faceCubicTensor_creation_bound (J : Split H K Y) (s : Finset ι)
    (T : ι → Op H) (A : ι → Op K) (cost : ι → ℝ)
    (hT : ∀ i ∈ s, ‖T i‖ ≤ cost i)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ v, ∑ i ∈ s, ‖A i v‖ ^ 2 ≤ M ^ 2 * ‖v‖ ^ 2) :
    ‖∑ i ∈ s, J.left.pull (T i) * J.right.pull ((A i).adjoint)‖ ≤
      M * Real.sqrt (∑ i ∈ s, (cost i) ^ 2) := by
  let B := ∑ i ∈ s, J.left.pull ((T i).adjoint) * J.right.pull (A i)
  have hB : B.adjoint = ∑ i ∈ s, J.left.pull (T i) * J.right.pull ((A i).adjoint) := by
    change star B = _
    rw [show B = _ from rfl, star_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [star_mul]
    simp only [ContinuousLinearMap.star_eq_adjoint, ← pullAdjoint, ContinuousLinearMap.adjoint_adjoint]
    exact (QG.Scalar.Records.split_commute J (T i) ((A i).adjoint)).eq.symm
  rw [← hB, ← ContinuousLinearMap.star_eq_adjoint, norm_star]
  exact faceCubicTensor_lowering_bound J s (fun i => (T i).adjoint) A cost
    (fun i hi => by simpa only [← ContinuousLinearMap.star_eq_adjoint, norm_star] using hT i hi) hM hA

end QG.Scalar.Laboratory
