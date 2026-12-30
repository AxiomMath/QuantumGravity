import QG.Geometry.Hamiltonian.CurvatureBulk
import QG.Geometry.Constraints.Weights

/-! Square-integrability of the spatial Ricci tensor on the strong ADM chart. -/

noncomputable section

open Matrix MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

variable {h : Metric3}

private theorem inverse_smooth (hh : MatSmooth 1 h) (hp : ∀ x, 0 < (h x).det) :
    MatSmooth 1 (fun x => (h x)⁻¹) := by
  have detSmooth {A : Metric3} (hA : MatSmooth 1 A) :
      ContDiff ℝ 1 (fun x => (A x).det) := by
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hA (σ i) i)
  intro i j
  rw [show (fun x => (h x)⁻¹ i j) = fun x =>
      (h x).det⁻¹ * ((h x).updateRow j (Pi.single i 1)).det by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]]
  refine ((detSmooth hh).inv fun x => (hp x).ne').mul (detSmooth ?_)
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simpa only [Matrix.updateRow_ne ha] using hh a b

private theorem inverse_derivative (hh : MatSmooth 1 h) (hp : ∀ x, 0 < (h x).det)
    (k : Axis) (x : Space3) :
    matD (fun y => (h y)⁻¹) k x = -((h x)⁻¹ * matD h k x * (h x)⁻¹) := by
  have hu (y : Space3) : IsUnit (h y).det := isUnit_iff_ne_zero.mpr (hp y).ne'
  have hprod : matD h k x * (h x)⁻¹ + h x * matD (fun y => (h y)⁻¹) k x = 0 := by
    rw [← matD_mul hh (inverse_smooth hh hp),
      show (fun y => h y * (h y)⁻¹) = (fun _ => 1) from funext fun y => mul_nonsing_inv _ (hu y),
      matD_const]
  calc
    _ = (h x)⁻¹ * (h x * matD (fun y => (h y)⁻¹) k x) := by
      rw [← mul_assoc, nonsing_inv_mul _ (hu x), one_mul]
    _ = _ := by rw [eq_neg_of_add_eq_zero_right hprod, mul_neg, mul_assoc]

/-- On Euclidean volume, bounded inverse and first metric derivatives
combine with square-integrable first and second derivatives to give
square-integrable spatial Ricci curvature. -/
theorem spatial_ricci_memLp (hh : MatSmooth 2 h) (hp : ∀ x, 0 < (h x).det)
    (hB : ∀ i j, MemLp (fun x => (h x)⁻¹ i j) ∞ volume)
    (h₁ : ∀ k i j, MemLp (entryD h k i j) 2 volume)
    (hFirstBound : ∀ k i j, MemLp (entryD h k i j) ∞ volume)
    (h₂ : ∀ k l i j, MemLp (partialD (entryD h l i j) k) 2 volume)
    (i j : Axis) : MemLp (fun x => ricci3 h x i j) 2 volume := by
  have hh₁ := hh.of_le (show 1 ≤ 2 by decide)
  have hBd (k i j : Axis) : MemLp (partialD (fun x => (h x)⁻¹ i j) k) 2 volume := by
    have he (x : Space3) : partialD (fun x => (h x)⁻¹ i j) k x =
        -(∑ a, (∑ b, (h x)⁻¹ i b * entryD h k b a x) * (h x)⁻¹ a j) := by
      change matD (fun x => (h x)⁻¹) k x i j = _
      rw [inverse_derivative hh₁ hp]
      simp only [Matrix.neg_apply, Matrix.mul_apply]
      rfl
    rw [funext he]
    have hProd (a : Axis) : MemLp (fun x => ∑ b, (h x)⁻¹ i b * entryD h k b a x) 2 volume :=
      memLp_finsetSum Finset.univ fun b _ => (hB i b).fun_mul (h₁ k b a)
    exact (memLp_finsetSum Finset.univ fun a _ => (hProd a).fun_mul (hB a j)).neg
  have hF (a i j : Axis) : MemLp (flatGamma h a i j) ∞ volume := by
    unfold flatGamma
    simpa only [div_eq_mul_inv, Pi.add_apply, Pi.sub_apply] using
      (((hFirstBound i a j).add (hFirstBound j a i)).sub (hFirstBound a i j)).mul_const ((2 : ℝ)⁻¹)
  have hF₂ (a i j : Axis) : MemLp (flatGamma h a i j) 2 volume := by
    unfold flatGamma
    simpa only [div_eq_mul_inv, Pi.add_apply, Pi.sub_apply] using
      (((h₁ i a j).add (h₁ j a i)).sub (h₁ a i j)).mul_const ((2 : ℝ)⁻¹)
  have hFd (k a i j : Axis) : MemLp (partialD (flatGamma h a i j) k) 2 volume := by
    rw [show partialD (flatGamma h a i j) k = _ from funext (partialD_flatGamma hh a i j k)]
    simpa only [Pi.add_apply, Pi.sub_apply, div_eq_mul_inv] using
      (((h₂ k i a j).add (h₂ k j a i)).sub (h₂ k a i j)).mul_const ((2 : ℝ)⁻¹)
  have hΓ₂ (a i j : Axis) : MemLp (fun x => gamma3 h x a i j) 2 volume := by
    simp_rw [gamma_formula]
    exact memLp_finsetSum Finset.univ fun b _ => (hB a b).fun_mul (hF₂ b i j)
  have hΓBound (a i j : Axis) : MemLp (fun x => gamma3 h x a i j) ∞ volume := by
    simp_rw [gamma_formula]
    exact memLp_finsetSum Finset.univ fun b _ => (hB a b).fun_mul (hF b i j)
  have hΓd (k a i j : Axis) :
      MemLp (partialD (fun x => gamma3 h x a i j) k) 2 volume := by
    have hI (b : Axis) (x : Space3) : DifferentiableAt ℝ (fun y => (h y)⁻¹ a b) x :=
      (inverse_smooth hh₁ hp).differentiable le_rfl a b x
    have he (x : Space3) : partialD (fun x => gamma3 h x a i j) k x =
        ∑ b, ((h x)⁻¹ a b * partialD (flatGamma h b i j) k x +
          partialD (fun y => (h y)⁻¹ a b) k x * flatGamma h b i j x) := by
      rw [show (fun y => gamma3 h y a i j) = _ from funext (gamma_formula h a i j)]
      rw [partialD_sum _ (f := fun b y => (h y)⁻¹ a b * flatGamma h b i j y)
        (fun b _ => (hI b x).mul (flatGamma_diff hh b i j x))]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [partialD_mul (hI b x) (flatGamma_diff hh b i j x),
        mul_comm (flatGamma h b i j x)]
    rw [funext he]
    exact memLp_finsetSum Finset.univ fun b _ =>
      ((hB a b).fun_mul (hFd k b i j)).add ((hBd k a b).fun_mul (hF b i j))
  unfold ricci3
  exact memLp_finsetSum Finset.univ fun k _ =>
    ((hΓd k k i j).sub (hΓd j k i k)).add (memLp_finsetSum Finset.univ fun l _ =>
      ((hΓBound k k l).fun_mul (hΓ₂ l i j)).sub ((hΓBound k j l).fun_mul (hΓ₂ l i k)))

end QG.Scalar.Geometry
