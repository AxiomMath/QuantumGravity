import QG.Geometry.Constraints.Flat
import QG.Geometry.Constraints.Density

/-! Separating the full linear divergence of scalar curvature. Every
remaining term has at least two decaying factors and two derivatives. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

def gammaError (h : Metric3) (a i j : Axis) : Function3 := fun x =>
  gamma3 h x a i j - flatGamma h a i j x

def ricciError (h : Metric3) (i j : Axis) : Function3 := fun x =>
  ricci3 h x i j - flatRicci h i j x

def scalarError (h : Metric3) : Function3 := fun x =>
  scalar3 h x - ∑ i, flatRicci h i i x

theorem inverse_error {M : Mat3} (hm : IsUnit M.det) (i j : Axis) :
    M⁻¹ i j - kr i j = ∑ k, (kr i k - M i k) * M⁻¹ k j := by
  change _ = ((1 - M) * M⁻¹) i j
  rw [sub_mul, one_mul, Matrix.mul_nonsing_inv M hm]
  rfl

theorem gamma_formula (h : Metric3) (a i j : Axis) (x : Space3) :
    gamma3 h x a i j = ∑ b, (h x)⁻¹ a b * flatGamma h b i j x := by
  simp only [gamma3, flatGamma, entryD, ← mul_div_assoc, ← Finset.sum_div]

theorem gamma_error_formula (h : Metric3) (a i j : Axis) (x : Space3) :
    gammaError h a i j x =
      ∑ b, ((h x)⁻¹ a b - kr a b) * flatGamma h b i j x := by
  simp [gammaError, gamma_formula, sub_mul, Finset.sum_sub_distrib, kr]

theorem ricci_error_formula {h : Metric3}
    (hh : ∀ i j, ContDiff ℝ 2 (fun y => h y i j))
    (hg : ∀ a i j, Differentiable ℝ (fun x => gamma3 h x a i j))
    (i j : Axis) (x : Space3) :
    ricciError h i j x = ∑ k, (partialD (gammaError h k i j) k x -
      partialD (gammaError h k i k) j x +
      ∑ l, (gamma3 h x k k l * gamma3 h x l i j - gamma3 h x k j l * gamma3 h x l i k)) := by
  have he (a b r l : Axis) : partialD (gammaError h a b r) l x =
      partialD (fun y => gamma3 h y a b r) l x - partialD (flatGamma h a b r) l x := by
    unfold gammaError
    simp only [partialD, fderiv_fun_sub (hg a b r x) (flatGamma_diff hh a b r x), sub_apply]
  rw [ricciError, ricci3, flatRicci, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [he, he]
  ring

theorem scalar_error_formula (h : Metric3) (x : Space3) :
    scalarError h x = (∑ i, ∑ j, ((h x)⁻¹ i j - kr i j) * ricci3 h x i j) +
      ∑ i, ricciError h i i x := by
  simp [scalarError, scalar3, ricciError, sub_mul, Finset.sum_sub_distrib, kr]

namespace PlaneBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {c : Constants} {C : Chart c} {L : E →ₗ[ℝ] Label} (H : PlaneBounds C L)
include H

theorem inverse_delta (n : ℕ) (i j : Axis) :
    Profile n 3 (fun y x => (metric c (L y) (C.solve (L y)) x)⁻¹ i j - kr i j) := by
  have h (k : Axis) : Profile n 3
      (fun y x => kr i k - metric c (L y) (C.solve (L y)) x i k) := by
    apply ((Profile.zero n 3).sub (H.perturbation n i k)).congr
    exact .of_forall fun _ => funext fun _ => by simp
  apply (Profile.sum Finset.univ (fun k _ => (h k).mul_right (H.inverse n k j))).congr
  filter_upwards [smallData_plane L C.radii.1] with y hy
  exact funext fun x => (inverse_error
    (isUnit_iff_ne_zero.mpr (metric_det_pos (C.branch _ hy).2.2.1 x).ne') i j).symm

theorem flat_connection (n : ℕ) (a i j : Axis) :
    Profile n 7 (fun y => flatGamma (metric c (L y) (C.solve (L y))) a i j) :=
  (((H.metric_deriv n i a j).add (H.metric_deriv n j a i)).sub
    (H.metric_deriv n a i j)).div_const 2

theorem connection_error (n : ℕ) (a i j : Axis) :
    Profile n 10 (fun y => gammaError (metric c (L y) (C.solve (L y))) a i j) := by
  apply (Profile.sum Finset.univ (fun b _ =>
    (H.inverse_delta n a b).mul (H.flat_connection n b i j))).congr
  exact .of_forall fun _ => funext fun _ => (gamma_error_formula ..).symm

theorem ricci_error (n : ℕ) (i j : Axis) :
    Profile n 14 (fun y => ricciError (metric c (L y) (C.solve (L y))) i j) := by
  apply (Profile.sum Finset.univ (fun k _ =>
    (((H.connection_error (n+1) k i j).diff k).sub
      ((H.connection_error (n+1) k i k).diff j)).add (Profile.sum Finset.univ (fun l _ =>
        ((H.gamma n k k l).mul (H.gamma n l i j)).sub
          ((H.gamma n k j l).mul (H.gamma n l i k)))))).congr
  have hg := eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun r =>
    (H.gamma 0 a b r).smooth.differentiable
  filter_upwards [smallData_plane L C.radii.1, hg] with y hy h
  have hu : ContDiff ℝ 2 (C.solve (L y)).u := by simpa using (C.branch _ hy).1.1 2
  exact funext fun x => (ricci_error_formula (metric_smooth₂ c _ hu) h i j x).symm

theorem scalar_error (n : ℕ) :
    Profile n 14 (fun y => scalarError (metric c (L y) (C.solve (L y)))) := by
  apply ((Profile.sum Finset.univ (fun i _ => Profile.sum Finset.univ (fun j _ =>
    (H.inverse_delta n i j).mul (H.ricci n i j)))).add
      (Profile.sum Finset.univ (fun i _ => H.ricci_error n i i))).congr
  exact .of_forall fun _ => funext fun _ => (scalar_error_formula ..).symm

end PlaneBounds
end QG.Geometry
