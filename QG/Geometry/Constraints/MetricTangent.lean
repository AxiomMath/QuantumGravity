import QG.Geometry.Constraints.Arity
import QG.Geometry.Constraints.Tangent

/-! The derivative of the nonlinear Ricci tensor at flat data is the
flat Ricci operator on the metric direction. Constants in the metric
drop out before applying the connection. -/

noncomputable section
namespace QG.Geometry
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : Constants} {C : Chart c} {L : E →ₗ[ℝ] Label}

def potentialFirst (C : Chart c) (L : E →ₗ[ℝ] Label) (z : E) : Potentials where
  u := first z (fun y => (C.solve (L y)).u)
  Y i := first z (fun y => (C.solve (L y)).Y i)

theorem flat_connection_zero (C : Chart c) (a i j : Axis) (x : Space3) :
    flatGamma (metric c 0 (C.solve 0)) a i j x = 0 := by
  simp [flatGamma, entryD, partialD]

theorem gamma_zero (C : Chart c) (a i j : Axis) (x : Space3) :
    gamma3 (metric c 0 (C.solve 0)) x a i j = 0 := congrFun (flat_gamma C a i j) x

theorem ricci_zero (C : Chart c) (i j : Axis) (x : Space3) :
    ricci3 (metric c 0 (C.solve 0)) x i j = 0 := congrFun (flat_ricci C i j) x

theorem q_tangent (L : E →ₗ[ℝ] Label) (z : E) (i j : Axis) :
    Tangent z (fun y => ⇑((L y).1.1.val i j)) ((L z).1.1.val i j) :=
  profile_linear z (fun t x => by simp)

theorem p_tangent (L : E →ₗ[ℝ] Label) (z : E) (i j : Axis) :
    Tangent z (fun y => ⇑((L y).2.1.val i j)) ((L z).2.1.val i j) :=
  profile_linear z (fun t x => by simp)

theorem phi_tangent (L : E →ₗ[ℝ] Label) (z : E) :
    Tangent z (fun y => ⇑((L y).1.2)) ((L z).1.2) :=
  profile_linear z (fun t x => by simp)

theorem pi_tangent (L : E →ₗ[ℝ] Label) (z : E) :
    Tangent z (fun y => ⇑((L y).2.2)) ((L z).2.2) :=
  profile_linear z (fun t x => by simp)

namespace PlaneBounds

variable [FiniteDimensional ℝ E] (H : PlaneBounds C L) (z : E)
include H

theorem tangent_metric (i j : Axis) :
    Tangent z (fun y x => metric c (L y) (C.solve (L y)) x i j)
      (fun x => metric c (L z) (potentialFirst C L z) x i j - kr i j) := by
  have hu := ((Tangent.const z (fun _ => 1)).add ((H.u 0).tangent z)).scale_right (kr i j)
  have ht := hu.add ((q_tangent L z i j).scale c.kappa)
  convert! ht using 1
  funext x
  simp only [metric, Matrix.of_apply, potentialFirst, Pi.zero_apply]
  ring

theorem tangent_metric_deriv (a i j : Axis) :
    Tangent z (fun y => entryD (metric c (L y) (C.solve (L y))) a i j)
      (entryD (metric c (L z) (potentialFirst C L z)) a i j) := by
  have he := (H.tangent_metric z i j).diff (H.metric_entry 1 i j) a
  convert! he using 1
  funext x
  simp [partialD, entryD, fderiv_sub_const]

theorem tangent_flatGamma (a i j : Axis) :
    Tangent z (fun y => flatGamma (metric c (L y) (C.solve (L y))) a i j)
      (flatGamma (metric c (L z) (potentialFirst C L z)) a i j) :=
  (((H.tangent_metric_deriv z i a j).add (H.tangent_metric_deriv z j a i)).sub
    (H.tangent_metric_deriv z a i j)).div_const 2

theorem tangent_gamma (a i j : Axis) :
    Tangent z (fun y x => gamma3 (metric c (L y) (C.solve (L y))) x a i j)
      (flatGamma (metric c (L z) (potentialFirst C L z)) a i j) := by
  have h (b : Axis) := (H.tangent_flatGamma z b i j).mul_left
    (fun x => by simp [flat_connection_zero]) (H.inverse 0 a b)
  have he := Tangent.sum Finset.univ fun b _ => h b
  simp only [map_zero, flat_metric, inv_one, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at he
  simp_rw [gamma_formula]
  exact he

theorem tangent_ricci (i j : Axis) :
    Tangent z (fun y x => ricci3 (metric c (L y) (C.solve (L y))) x i j)
      (flatRicci (metric c (L z) (potentialFirst C L z)) i j) := by
  have hd (k a b r : Axis) := (H.tangent_gamma z a b r).diff (H.gamma 1 a b r) k
  have h (k : Axis) :=
    ((hd k k i j).sub (hd j k i k)).add (Tangent.sum Finset.univ fun l _ =>
      ((H.tangent_gamma z k k l).mul (H.tangent_gamma z l i j)).sub
        ((H.tangent_gamma z k j l).mul (H.tangent_gamma z l i k)))
  have he := Tangent.sum Finset.univ fun k _ => h k
  simp only [map_zero, gamma_zero, zero_mul, mul_zero, add_zero, sub_zero, Finset.sum_const_zero] at he
  exact he

theorem tangent_trace :
    Tangent z (fun y => scalar3 (metric c (L y) (C.solve (L y))))
      (fun x => ∑ i, flatRicci (metric c (L z) (potentialFirst C L z)) i i x) := by
  have he := Tangent.sum Finset.univ fun i _ => Tangent.sum Finset.univ fun j _ =>
    (H.tangent_ricci z i j).mul_left (fun x => by simp [ricci_zero]) (H.inverse 0 i j)
  simp only [map_zero, flat_metric, inv_one, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at he
  exact he

theorem tangent_momentum (i j : Axis) :
    Tangent z (fun y x => piTensor c (L y) (C.solve (L y)) x i j)
      (fun x => piTensor c (L z) (potentialFirst C L z) x i j) := by
  have hY (k l : Axis) := ((H.Y 0 k).tangent z).diff (H.Y 1 k) l
  exact ((((p_tangent L z i j).div_const c.kappa).add (hY j i)).add (hY i j)).sub
    ((Tangent.sum Finset.univ fun k _ => hY k k).scale (2/3 * kr i j))

end PlaneBounds
end QG.Geometry
