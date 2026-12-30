import QG.Geometry.Constraints.WithConstant
import QG.Geometry.Constraints.FieldBounds

/-! The curvature terms on the weighted space. We differentiate the
product in the connection error before combining its two derivatives
with the quadratic connection terms. This keeps the improved decay. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℕ} {h : E → Metric3}

theorem WithConstant.det {n : ℕ} (hh : ∀ i j, WithConstant n (fun y x => h y x i j)) :
    WithConstant n (fun y x => (h y x).det) := by
  simp only [Matrix.det_apply']
  apply WithConstant.sum
  intro σ _
  exact (WithConstant.const n _).mul (WithConstant.prod _ fun i _ => hh (σ i) i)

theorem WithConstant.inverse {n : ℕ} (hh : ∀ i j, WithConstant n (fun y x => h y x i j))
    (h0 : ∀ x, h 0 x = 1) (i j : Axis) :
    WithConstant n (fun y x => (h y x)⁻¹ i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((WithConstant.det hh).inv (fun x => by rw [h0, Matrix.det_one])).mul
  apply WithConstant.det
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact WithConstant.const _ _
  · simp only [Matrix.updateRow_ne ha]
    exact hh a b

structure MetricGerm (s : ℕ) (h : E → Metric3) : Prop where
  entry (i j : Axis) : WithConstant (s+2) (fun y x => h y x i j)
  origin (x : Space3) : h 0 x = 1

theorem FieldBounds.metric {z : E → Fields} {p : E → Potentials}
    (H : FieldBounds s z p) (c : Constants) :
    MetricGerm s (fun y => (z y).metric c (p y)) :=
  ⟨fun i j => ⟨kr i j, H.perturbation c i j⟩, H.metric_zero c⟩

namespace MetricGerm
variable (H : MetricGerm s h)
include H

theorem smooth₂ : ∀ᶠ y in 𝓝 0, ∀ i j, ContDiff ℝ 2 (fun x => h y x i j) :=
  eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (H.entry i j).smooth.mono fun _ hy => hy.of_le (by simp)

theorem inverse (i j : Axis) : WithConstant (s+2) (fun y x => (h y x)⁻¹ i j) :=
  WithConstant.inverse H.entry H.origin i j

theorem inverse_delta (i j : Axis) :
    SobGerm (s+2) 0 false (fun y x => (h y x)⁻¹ i j - kr i j) :=
  (H.inverse i j).subtract fun x => by simp [H.origin, Matrix.one_apply, kr]

theorem density : WithConstant (s+2) (fun y x => Real.sqrt (h y x).det) :=
  (WithConstant.det H.entry).sqrt fun x => by rw [H.origin, Matrix.det_one]

theorem density_delta :
    SobGerm (s+2) 0 false (fun y x => Real.sqrt (h y x).det - 1) :=
  H.density.subtract fun x => by rw [H.origin, Matrix.det_one, Real.sqrt_one]

theorem inv_density : WithConstant (s+2) (fun y x => (Real.sqrt (h y x).det)⁻¹) :=
  H.density.inv fun x => by rw [H.origin, Matrix.det_one, Real.sqrt_one]

theorem flat_connection (a i j : Axis) :
    SobGerm (s+1) 1 false (fun y => flatGamma (h y) a i j) :=
  ((((H.entry a j).diff i).add ((H.entry a i).diff j)).sub
    ((H.entry i j).diff a)).div_const 2

theorem connection (a i j : Axis) :
    SobGerm (s+1) 1 false (fun y x => gamma3 (h y) x a i j) := by
  apply (SobGerm.sum Finset.univ (fun b _ =>
    (H.inverse a b).down.mul_left (H.flat_connection b i j))).congr
  exact .of_forall fun _ => funext fun _ => (gamma_formula ..).symm

theorem connection_error (a i j : Axis) :
    SobGerm (s+1) 1 true (fun y => gammaError (h y) a i j) := by
  apply (SobGerm.sum Finset.univ (fun b _ =>
    (H.inverse_delta a b).down.mul (H.flat_connection b i j))).congr
  exact .of_forall fun _ => funext fun _ => (gamma_error_formula ..).symm

theorem connection_error_deriv (a i j k : Axis) :
    SobGerm s 2 true (fun y => partialD (gammaError (h y) a i j) k) := by
  let W (b : Axis) (y : E) (x : Space3) :=
    ((h y x)⁻¹ a b - kr a b) * flatGamma (h y) b i j x
  have hd (b : Axis) : SobGerm s 2 true (diff k (W b)) :=
    (H.inverse_delta a b).down.diff_mul (H.flat_connection b i j) k
  have hf (b : Axis) : ∀ᶠ y in 𝓝 0, Differentiable ℝ (W b y) :=
    ((H.inverse_delta a b).down.mul (H.flat_connection b i j)).differentiable
  apply (SobGerm.sum Finset.univ (fun b _ => hd b)).congr
  filter_upwards [eventually_all.mpr hf] with y hy
  have he : gammaError (h y) a i j = fun x => ∑ b, W b y x :=
    funext (gamma_error_formula (h y) a i j)
  rw [he]
  exact funext fun x => (partialD_sum _ (f := fun b => W b y) (fun b _ => hy b x) k).symm

theorem ricci (i j : Axis) : SobGerm s 2 false (fun y x => ricci3 (h y) x i j) := by
  unfold ricci3
  apply SobGerm.sum
  intro k _
  apply (((H.connection k i j).diff k).sub ((H.connection k i k).diff j)).add
  apply SobGerm.sum
  intro l _
  exact (((H.connection k k l).down.mul (H.connection l i j).down).sub
    ((H.connection k j l).down.mul (H.connection l i k).down)).of_quadratic

theorem scalar : SobGerm s 2 false (fun y x => scalar3 (h y) x) :=
  SobGerm.sum _ fun i _ => SobGerm.sum _ fun j _ =>
    (H.inverse i j).down.down.mul_left (H.ricci i j)

theorem ricci_error (i j : Axis) :
    SobGerm s 2 true (fun y => ricciError (h y) i j) := by
  apply (SobGerm.sum Finset.univ (fun k _ =>
    ((H.connection_error_deriv k i j k).sub (H.connection_error_deriv k i k j)).add
      (SobGerm.sum Finset.univ (fun l _ =>
        ((H.connection k k l).down.mul (H.connection l i j).down).sub
          ((H.connection k j l).down.mul (H.connection l i k).down))))).congr
  have hg := eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun r =>
    (H.connection a b r).differentiable
  filter_upwards [H.smooth₂, hg] with y hy hy'
  exact funext fun x => (ricci_error_formula hy hy' i j x).symm

theorem scalar_error : SobGerm s 2 true (fun y => scalarError (h y)) := by
  apply ((SobGerm.sum Finset.univ (fun i _ => SobGerm.sum Finset.univ (fun j _ =>
    (H.inverse_delta i j).down.down.mul (H.ricci i j)))).add
    (SobGerm.sum Finset.univ (fun i _ => H.ricci_error i i))).congr
  exact .of_forall fun _ => funext fun _ => (scalar_error_formula ..).symm

theorem remainder : SobGerm s 2 true (fun y => curvatureRemainder (h y)) := by
  apply ((H.density_delta.down.down.mul H.scalar).add H.scalar_error).congr
  exact .of_forall fun _ => funext fun _ => by
    simp only [scalarError, curvatureRemainder, curvatureVolume]
    ring

end MetricGerm
end QG.Geometry
