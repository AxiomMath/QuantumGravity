import QG.Scalar.Geometry.MassVariation.NonnegativeVacuum
import Mathlib.LinearAlgebra.Trace

/-! The algebraic obstruction at quadratic zeros and the regularized fourth-root equation. -/

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff ENNReal Topology
namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry

open private grad2_fourth partialD_fourth from QG.Scalar.Geometry.MassVariation.MassRayConformalPolynomial
open private grad2_continuous from QG.Geometry.Hamiltonian.BulkContinuity

/-- No nonzero real symmetric Hessian can satisfy the homogeneous
quadratic vacuum identity. When its trace is nonzero the normalized
matrix would be a projection of rank three halves. -/
theorem quadratic_vacuum_hessian_eq_zero (A : Mat3) (hs : A.transpose = A)
    (hA : (3 : ℝ) • (A * A) = (2 * A.trace) • A) : A = 0 := by
  by_cases hT : A.trace = 0
  · have hAA : A * A = 0 := by
      simpa [hT, smul_eq_zero] using hA
    ext i j
    have he : (∑ k, A i k ^ 2) = 0 := by
      have h := congrFun (congrFun hAA i) i
      change (∑ k, A i k * A k i) = 0 at h
      have hsymm (k : Axis) : A k i = A i k := congrFun (congrFun hs i) k
      simpa only [hsymm, pow_two] using h
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun k (_ : k ∈ Finset.univ) =>
      sq_nonneg (A i k))).mp he j (Finset.mem_univ j)
    exact eq_zero_of_pow_eq_zero h
  · let c : ℝ := 2 * A.trace
    have hc : c ≠ 0 := mul_ne_zero (by norm_num) hT
    let P : Mat3 := (3 / c) • A
    have hP : P * P = P := by
      have he : A * A = (c / 3) • A := by
        apply (smul_right_injective Mat3 (by norm_num : (3 : ℝ) ≠ 0))
        change (3 : ℝ) • (A * A) = (3 : ℝ) • ((c / 3) • A)
        rw [hA, smul_smul, show 3 * (c / 3) = c by ring]
      rw [show P = (3 / c) • A from rfl, Matrix.smul_mul, Matrix.mul_smul, he, smul_smul, smul_smul]
      congr 1
      field_simp
    have ht : P.trace = 3 / 2 := by
      change (((3 / c) • A : Mat3)).trace = _
      rw [Matrix.trace_smul, smul_eq_mul]
      dsimp [c]
      field_simp
    let p : (Axis → ℝ) →ₗ[ℝ] (Axis → ℝ) := P.toLin'
    have hp : IsIdempotentElem p := by
      change p * p = p
      change P.toLin'.comp P.toLin' = P.toLin'
      rw [← Matrix.toLin'_mul, hP]
    have hRank := ((LinearMap.isProj_range_iff_isIdempotentElem p).mpr hp).trace
    rw [show LinearMap.trace ℝ (Axis → ℝ) p = P.trace from Matrix.trace_toLin'_eq P, ht] at hRank
    have hImpossible : (2 * Module.finrank ℝ (LinearMap.range p) : ℕ) = 3 := by
      exact_mod_cast (show (2 : ℝ) * (Module.finrank ℝ (LinearMap.range p) : ℝ) = 3 by linarith)
    omega

/-- The polynomial vacuum identity and nonnegativity imply a
nonnegative Laplacian, including on the zero set. -/
theorem grad2_nonnegative_of_vacuum_polynomial {h : Function3} (hs : ContDiff ℝ 2 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0) :
    ∀ x, 0 ≤ grad2 h x := by
  intro x
  by_contra! hx
  have hneg : ∀ᶠ y in 𝓝 x, grad2 h y < 0 :=
    (grad2_continuous hs).continuousAt.eventually (gt_mem_nhds hx)
  have hz : h =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hneg] with y hy
    by_contra hY
    have hypos := lt_of_le_of_ne (hn y) (Ne.symm hY)
    have hc := mul_neg_of_pos_of_neg (mul_pos (by norm_num : (0 : ℝ) < 4) hypos) hy
    have hp : 0 ≤ 3 * (∑ i, (partialD h i y)^2) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg (partialD h i y))
    linarith only [he y, hc, hp]
  have hzD (i : Axis) : partialD h i =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hz.fderiv (𝕜 := ℝ)] with y hy
    change fderiv ℝ h y = fderiv ℝ (fun _ : Space3 => (0 : ℝ)) y at hy
    simp [partialD, hy]
  have hdd (i : Axis) : partialD (partialD h i) i x = 0 := by
    simp [partialD, (hzD i).fderiv_eq]
  simp [grad2, hdd] at hx

/-- The strictly positive regularization has an exact Laplacian
formula and is subharmonic. No differentiability of the unregularized
fourth root is used. -/
theorem fourth_root_regularized_laplacian {h : Function3} (hs : ContDiff ℝ 2 h)
    (hn : ∀ x, 0 ≤ h x)
    (he : ∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    let u : Function3 := fun x => (h x + ε) ^ ((4 : ℝ)⁻¹)
    ContDiff ℝ 2 u ∧ ∀ x,
      grad2 u x = ε * grad2 h x / (4 * u x ^ 7) ∧ 0 ≤ grad2 u x := by
  let u : Function3 := fun x => (h x + ε) ^ ((4 : ℝ)⁻¹)
  have hm (x : Space3) : 0 < h x + ε := add_pos_of_nonneg_of_pos (hn x) hε
  have hu (x : Space3) : 0 < u x := Real.rpow_pos_of_pos (hm x) _
  have huS : ContDiff ℝ 2 u := (hs.add contDiff_const).rpow_const_of_ne fun x => (hm x).ne'
  have hu4 : (fun x => u x ^ 4) = fun x => h x + ε := by
    funext x
    change ((h x + ε) ^ ((4 : ℝ)⁻¹)) ^ (4 : ℕ) = h x + ε
    rw [← Real.rpow_natCast, show (↑(4 : ℕ) : ℝ) = 4 by norm_num,
      ← Real.rpow_mul (hm x).le, inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), Real.rpow_one]
  have hd (i : Axis) : partialD (fun x => h x + ε) i = partialD h i := by
    funext x
    simp [partialD, fderiv_add_const]
  have hD (i : Axis) (x : Space3) : partialD h i x = 4 * u x ^ 3 * partialD u i x := by
    rw [← hd i, ← hu4, partialD_fourth (huS.differentiable (by decide) x) i]
  have hΔ (x : Space3) : grad2 h x =
      4 * u x ^ 3 * grad2 u x + 12 * u x ^ 2 * ∑ i, (partialD u i x)^2 := by
    have hE : grad2 h = grad2 (fun z => h z + ε) := by
      funext z
      simp only [grad2, hd]
    rw [hE, ← hu4, grad2_fourth huS]
  refine ⟨huS, fun x => ?_⟩
  have hpoly : 3 * (∑ i, (partialD h i x)^2) -
      4 * (h x + ε) * grad2 h x = -4 * ε * grad2 h x := by
    linear_combination he x
  rw [← congrFun hu4 x] at hpoly
  nth_rw 1 [hΔ x] at hpoly
  simp only [hD, mul_pow, ← Finset.mul_sum] at hpoly
  have heq : grad2 u x * (4 * u x ^ 7) = ε * grad2 h x := by
    linear_combination (-1 / 4 : ℝ) * hpoly
  have hp : 0 < 4 * u x ^ 7 := mul_pos (by norm_num) (pow_pos (hu x) 7)
  refine ⟨(eq_div_iff hp.ne').2 heq, ?_⟩
  exact nonneg_of_mul_nonneg_left (heq ▸ mul_nonneg hε.le
    (grad2_nonnegative_of_vacuum_polynomial hs hn he x)) hp

end QG.Scalar.Geometry
