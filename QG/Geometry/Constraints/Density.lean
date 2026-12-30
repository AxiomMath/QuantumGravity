import QG.Geometry.Constraints.MetricProfile
import QG.Geometry.Constraints.Symmetry

/-! The complete density catalogue, with arbitrary derivative orders.
Each iterated covariant derivative gains one full power of decay. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {c : Constants} {C : Chart c} {L : E →ₗ[ℝ] Label} {n d j : ℕ}

namespace PlaneBounds

variable (H : PlaneBounds C L)
include H

theorem trace (n : ℕ) :
    Profile n 7 (fun y x => dot3 (metric c (L y) (C.solve (L y)) x)
      (piTensor c (L y) (C.solve (L y)) x)) := by
  unfold dot3
  exact Profile.sum _ fun i _ => Profile.sum _ fun j _ =>
    (H.metric_entry n i j).mul_left (H.momentum n i j)

theorem lower (n : ℕ) (i j : Axis) :
    Profile n 7 (fun y x => (metric c (L y) (C.solve (L y)) x *
      piTensor c (L y) (C.solve (L y)) x * metric c (L y) (C.solve (L y)) x) i j) := by
  simp only [Matrix.mul_apply]
  apply Profile.sum
  intro k _
  apply Profile.mul_right _ (H.metric_entry n k j)
  exact Profile.sum _ fun l _ => (H.metric_entry n i l).mul_left (H.momentum n l k)

theorem base (n : ℕ) (a : SourceTensor) (l : List Axis) :
    Profile n 7 (fun y => baseTensor C (L y) a l) := by
  cases a <;> rcases l with _ | ⟨i, _ | ⟨j, _ | l⟩⟩ <;>
    simp only [baseTensor] <;> try exact Profile.zero _ _
  · exact (H.ricci n i j).weaken (by decide)
  · simp only [div_eq_mul_inv]
    exact ((Profile.const _ c.gamma).mul_left ((H.lower n i j).sub
      (((H.metric_entry n i j).mul_left (H.trace n)).mul_right
        (Profile.const _ _)))).mul_right (H.inv_volume n)
  · simp only [div_eq_mul_inv]
    exact (profile_pi L n 7).mul_right (H.inv_volume n)
  · exact (profile_phi L (n+1) 3).diff i

theorem cov {T : E → CovTensor}
    (ht : ∀ l, Profile (n+1) d (fun y => T y l)) (l : List Axis) :
    Profile n (d+4) (fun y => covariant (metric c (L y) (C.solve (L y))) (T y) l) := by
  cases l with
  | nil => exact Profile.zero _ _
  | cons i l =>
    simp only [covariant]
    apply ((ht l).diff i).sub
    apply Profile.sum
    intro r _
    apply Profile.sum
    intro k _
    exact ((H.gamma n k i l[r]).mul (ht (l.set r.val k)).lower).weaken (by omega)

theorem factor (a : SourceTensor) (k n : ℕ) (l : List Axis) :
    Profile n (7 + 4*k) (fun y =>
      (covariant (metric c (L y) (C.solve (L y))))^[k] (baseTensor C (L y) a) l) := by
  induction k generalizing n l with
  | zero => exact H.base n a l
  | succ k ih =>
    simp only [Function.iterate_succ_apply', Nat.mul_succ, ← Nat.add_assoc]
    exact H.cov (T := fun y =>
      (covariant (metric c (L y) (C.solve (L y))))^[k] (baseTensor C (L y) a)) (ih _) l

theorem tensor_product (factors : List Factor) (l : List Axis) (n : ℕ) :
    Profile n (7 * factors.length) (fun y x => tensorProductAt C (L y) x factors l) := by
  induction factors generalizing l with
  | nil => exact Profile.const n 1
  | cons a rest ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact ((H.factor a.field a.derivatives n (l.take a.rank)).weaken
      (Nat.le_add_right 7 _)).mul (ih (l.drop a.rank))

theorem density (ν : Contraction j) (n : ℕ) :
    Profile n (7 * j) (fun y => ν.density C (L y)) := by
  unfold Contraction.density
  apply (H.volume_form n).mul_left
  apply Profile.sum
  intro a _
  have ht := H.tensor_product ν.factors (List.ofFn a) n
  rw [ν.arity] at ht
  apply ht.mul_right
  apply Profile.prod
  intro i _
  by_cases hi : i < ν.pair i
  · simp only [ite_eq_left hi]
    exact H.inverse n _ _
  · simp only [ite_eq_right hi]
    exact Profile.const _ _

theorem integral (ν : Contraction j) (hj : 2 ≤ j) :
    (∀ᶠ y in 𝓝 0, Integrable (ν.density C (L y))) ∧
    AnalyticAt ℝ (fun y => ∫ x, ν.density C (L y) x) 0 :=
  (H.density ν 0).bound.integral (by omega)

theorem mixed (ν : Contraction j) (hj : 2 ≤ j) (v : Fin n → E) :
    Integrable (variation (fun y => ν.density C (L y)) v) ∧
    iteratedFDeriv ℝ n (fun y => ∫ x, ν.density C (L y) x) 0 v =
      ∫ x, variation (fun y => ν.density C (L y)) v x :=
  (H.density ν 0).bound.integral_variation (by omega) v

end PlaneBounds
end QG.Geometry
