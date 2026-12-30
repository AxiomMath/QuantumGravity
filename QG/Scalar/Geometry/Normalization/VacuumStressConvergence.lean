import QG.Scalar.Geometry.Normalization.VacuumStressTrace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Compactly supported Lebesgue tests for the fourth-root stress. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

private theorem scalarStress_contDiff {u : Function3} (hu : ContDiff ℝ 2 u) (i j : Axis) :
    ContDiff ℝ 1 (fun x => scalarStress (partialD u) x i j) := by
  have hd (k : Axis) : ContDiff ℝ 1 (partialD u k) := partialD_smooth hu k
  exact ((hd i).mul (hd j)).sub
    ((ContDiff.sum fun k _ => (hd k).pow 2).mul contDiff_const |>.div_const 2)

/-- The divergence of the Euclidean scalar stress is the Laplacian
times the gradient, pointwise for a twice continuously differentiable field. -/
theorem scalarStress_divergence {u : Function3} (hu : ContDiff ℝ 2 u) (i : Axis) (x : Space3) :
    (∑ j, partialD (fun y => scalarStress (partialD u) y i j) j x) =
      partialD u i x * grad2 u x := by
  have hd (j : Axis) : DifferentiableAt ℝ (partialD u j) x :=
    (partialD_smooth (m := 1) hu j).differentiable one_ne_zero x
  have hDiag (j : Axis) :
      partialD (fun y => (∑ k, (partialD u k y)^2) * kr i j / 2) j x =
        (∑ k, partialD u k x * partialD (partialD u k) j x) * kr i j := by
    have hdk (k : Axis) : DifferentiableAt ℝ (fun y => (partialD u k y)^2) x := (hd k).pow 2
    have he (k : Axis) :
        fderiv ℝ (fun y => (partialD u k y)^2) x (axis j) =
          2 * (partialD u k x * partialD (partialD u k) j x) := by
      simpa only [pow_two, ← two_mul, partialD, fderiv_fun_mul (hd k) (hd k),
        _root_.add_apply, smul_apply, smul_eq_mul] using
        (show fderiv ℝ (fun y => partialD u k y * partialD u k y) x (axis j) =
            2 * (partialD u k x * fderiv ℝ (partialD u k) x (axis j)) by
          rw [fderiv_fun_mul (hd k) (hd k)]
          simp only [_root_.add_apply, smul_apply, smul_eq_mul]
          ring)
    simp only [partialD, div_eq_mul_inv] at *
    rw [fderiv_mul_const ((DifferentiableAt.fun_sum fun k _ => hdk k).mul_const _),
      fderiv_mul_const (DifferentiableAt.fun_sum fun k _ => hdk k)]
    simp only [smul_apply, smul_eq_mul, fderiv_fun_sum fun k _ => hdk k,
      _root_.sum_apply, he, ← Finset.mul_sum]
    ring
  have hTerm (j : Axis) : partialD (fun y => scalarStress (partialD u) y i j) j x =
      partialD u i x * partialD (partialD u j) j x +
      partialD u j x * partialD (partialD u i) j x -
      (∑ k, partialD u k x * partialD (partialD u k) j x) * kr i j := by
    have hp : DifferentiableAt ℝ (fun y => partialD u i y * partialD u j y) x :=
      (hd i).mul (hd j)
    have hm : DifferentiableAt ℝ (fun y => (∑ k, (partialD u k y)^2) * kr i j / 2) x :=
      by
        have hsum : DifferentiableAt ℝ (fun y => ∑ k, (partialD u k y)^2) x :=
          DifferentiableAt.fun_sum fun k _ => (hd k).pow 2
        simp only [div_eq_mul_inv]
        exact (hsum.mul_const (kr i j)).mul_const ((2 : ℝ)⁻¹)
    change partialD (fun y => partialD u i y * partialD u j y -
      (∑ k, (partialD u k y)^2) * kr i j / 2) j x = _
    have hSub : partialD (fun y => partialD u i y * partialD u j y -
        (∑ k, (partialD u k y)^2) * kr i j / 2) j x =
        partialD (fun y => partialD u i y * partialD u j y) j x -
        partialD (fun y => (∑ k, (partialD u k y)^2) * kr i j / 2) j x := by
      let A : Function3 := fun y => partialD u i y * partialD u j y
      let B : Function3 := fun y => (∑ k, (partialD u k y)^2) * kr i j / 2
      change fderiv ℝ (fun y => A y - B y) x (axis j) =
        fderiv ℝ A x (axis j) - fderiv ℝ B x (axis j)
      rw [fderiv_fun_sub (show DifferentiableAt ℝ A x from hp)
        (show DifferentiableAt ℝ B x from hm), _root_.sub_apply]
    rw [hSub, partialD_mul (hd i) (hd j), hDiag]
  simp only [hTerm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, grad2]
  have he (j : Axis) :
      (∑ k, partialD u k x * partialD (partialD u k) j x) * kr i j =
        if i = j then ∑ k, partialD u k x * partialD (partialD u k) i x else 0 := by
    by_cases hij : i = j <;> simp [kr, hij]
  simp only [he, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [partialD_comm hu i]
  ring

private theorem compact_partialD_pairing {f φ : Function3} (hf : ContDiff ℝ 1 f)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (j : Axis) :
    (∫ x, f x * partialD φ j x) = -(∫ x, partialD f j x * φ x) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure Space3)) (v := axis j)
  · exact ((partialD_continuous hf j).mul hφ.continuous).integrable_of_hasCompactSupport
      hφc.mul_left
  · exact (hf.continuous.mul (partialD_continuous hφ j)).integrable_of_hasCompactSupport
      (hφc.fderiv_apply ℝ (axis j)).mul_left
  · exact (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  · exact fun x _ => hf.differentiable one_ne_zero x
  · exact fun x _ => hφ.differentiable one_ne_zero x

/-- The exact signed source for compact tests of a smooth scalar stress. -/
theorem scalarStress_compact_pairing {u φ : Function3} (hu : ContDiff ℝ 2 u)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (i : Axis) :
    (∑ j, ∫ x, scalarStress (partialD u) x i j * partialD φ j x) =
      -(∫ x, (partialD u i x * grad2 u x) * φ x) := by
  simp_rw [compact_partialD_pairing (scalarStress_contDiff hu i _) hφ hφc]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum]
  · simp_rw [← Finset.sum_mul, scalarStress_divergence hu]
  · intro j _
    exact ((partialD_continuous (scalarStress_contDiff hu i j) j).mul hφ.continuous)
      |>.integrable_of_hasCompactSupport hφc.mul_left

open private grad2_continuous from QG.Geometry.Hamiltonian.BulkContinuity

/-- Move both spatial derivatives to a compactly supported test by
Lebesgue integration by parts. -/
theorem grad2_compact_pairing {u φ : Function3} (hu : ContDiff ℝ 2 u)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    (∫ x, u x * grad2 φ x) = ∫ x, grad2 u x * φ x := by
  have hu₁ : ContDiff ℝ 1 u := hu.of_le (by decide)
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by decide)
  have hcd (j : Axis) : HasCompactSupport (partialD φ j) := hφc.fderiv_apply ℝ (axis j)
  have hLeft (j : Axis) : Integrable (fun x => u x * partialD (partialD φ j) j x) :=
    (hu.continuous.mul (partialD_continuous (partialD_smooth (m := 1) hφ j) j))
      |>.integrable_of_hasCompactSupport ((hcd j).fderiv_apply ℝ (axis j)).mul_left
  have hRight (j : Axis) : Integrable (fun x => partialD (partialD u j) j x * φ x) :=
    ((partialD_continuous (partialD_smooth (m := 1) hu j) j).mul hφ.continuous)
      |>.integrable_of_hasCompactSupport hφc.mul_left
  simp only [grad2, Finset.mul_sum, Finset.sum_mul, integral_finsetSum _ fun j _ => hLeft j,
    integral_finsetSum _ fun j _ => hRight j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [compact_partialD_pairing hu₁ (partialD_smooth hφ j) (hcd j),
    compact_partialD_pairing (partialD_smooth hu j) hφ₁ hφc, neg_neg]

/-- The local mass of a nonnegative Laplacian depends on the field's
supremum and the fixed cutoff, uniformly in derivatives of the field. -/
theorem grad2_local_mass_le {u χ : Function3} {K : Set Space3}
    (hu : ContDiff ℝ 2 u) (hχ : ContDiff ℝ 2 χ) (hχc : HasCompactSupport χ)
    (hK : IsCompact K) (hPlateau : ∀ x ∈ K, χ x = 1)
    (hχn : ∀ x, 0 ≤ χ x) (hn : ∀ x, 0 ≤ grad2 u x)
    {C : ℝ} (hB : ∀ x, ‖u x‖ ≤ C) :
    (∫ x in K, grad2 u x) ≤ C * ∫ x, ‖grad2 χ x‖ := by
  have hΔχc : HasCompactSupport (grad2 χ) := by
    refine HasCompactSupport.intro hχc fun x hx => ?_
    unfold grad2
    refine Finset.sum_eq_zero fun j _ => ?_
    have hxd : x ∉ tsupport (partialD χ j) :=
      fun hj => hx (tsupport_fderiv_apply_subset ℝ (axis j) hj)
    simp only [partialD, fderiv_of_notMem_tsupport ℝ hxd, _root_.zero_apply]
  have hi : Integrable (fun x => grad2 u x * χ x) :=
    ((grad2_continuous hu).mul hχ.continuous).integrable_of_hasCompactSupport hχc.mul_left
  have hI : Integrable (fun x => u x * grad2 χ x) :=
    (hu.continuous.mul (grad2_continuous hχ)).integrable_of_hasCompactSupport hΔχc.mul_left
  have hDom : Integrable (fun x => C * ‖grad2 χ x‖) :=
    (((grad2_continuous hχ).integrable_of_hasCompactSupport hΔχc).norm).const_mul C
  calc
    _ = ∫ x in K, grad2 u x * χ x := by
      apply setIntegral_congr_fun hK.measurableSet
      intro x hx
      change grad2 u x = grad2 u x * χ x
      rw [hPlateau x hx, mul_one]
    _ ≤ ∫ x, grad2 u x * χ x :=
      setIntegral_le_integral hi (.of_forall fun x => mul_nonneg (hn x) (hχn x))
    _ = ∫ x, u x * grad2 χ x := (grad2_compact_pairing hu hχ hχc).symm
    _ ≤ ∫ x, C * ‖grad2 χ x‖ := integral_mono hI hDom fun x => by
      calc
        u x * grad2 χ x ≤ ‖u x * grad2 χ x‖ := le_abs_self _
        _ = ‖u x‖ * ‖grad2 χ x‖ := norm_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
    _ = _ := integral_const_mul C _

end QG.Scalar.Geometry
