import QG.Geometry.Hamiltonian.ShiftIntegral
import QG.Geometry.Constraints.GaugeExpression
import QG.Geometry.Constraints.FrameGerm

/-! The two integrations by parts in the curvature term with a
nonconstant lapse. We compare a metric h to g before differentiating.
The extra tensor multiplying the connection trace vanishes at h = g. -/

noncomputable section
open Matrix Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

structure RegularMetric (h : Metric3) : Prop where
  smooth : MatSmooth 2 h
  symm : ∀ x, (h x).IsSymm
  pos : ∀ x, 0 < (h x).det
  volume : ContDiff ℝ 1 (fun x => Real.sqrt (h x).det)

theorem MetricGerm.regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {h : E → Metric3} (H : MetricGerm s h) :
    ∀ᶠ y in 𝓝 0, (∀ x, (h y x).IsSymm) → RegularMetric (h y) := by
  filter_upwards [H.smooth₂, H.positive_det, H.volume_smooth] with y hm hp hv hs
  exact ⟨hm, hs, hp, hv⟩

variable {h g : Metric3}

theorem RegularMetric.density_div (H : RegularMetric h) (k : Axis) (x : Space3) :
    (∑ i, matD (densInv h) i x i k) =
      -(∑ i, ∑ j, densInv h x i j * gamma3 h x k i j) := by
  have ht : (∑ i, ∑ l, gamma3 h x l i l * densInv h x i k) =
      ∑ i, ∑ l, gamma3 h x i i l * densInv h x l k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
      rw [gamma_symm H.symm i l i]
  simp only [matD_densInv H.smooth H.symm H.pos, Finset.sum_sub_distrib, ht,
    sub_self, zero_sub, mul_comm (densInv h x _ _) (gamma3 h x k _ _)]

namespace CurvatureChange

def ratio (h g : Metric3) (x : Space3) := Real.sqrt (h x).det / Real.sqrt (g x).det

def connection (h g : Metric3) (x : Space3) (a i j : Axis) :=
  gamma3 h x a i j - gamma3 g x a i j

def flux (h g : Metric3) (k : Axis) (x : Space3) :=
  connFlux (densInv h x) (connection h g x) k

def lapseTensor (h g : Metric3) (x : Space3) :=
  densInv h x - densInv g x + (ratio h g x - 1) • densInv g x

def defect (h g : Metric3) (x : Space3) :=
  densInv h x - ratio h g x • densInv g x

def traceTerm (h g : Metric3) (k : Axis) (x : Space3) :=
  ∑ i, defect h g x i k * ∑ j, connection h g x j i j

variable (H : RegularMetric h) (G : RegularMetric g)
include H G

theorem ratio_smooth : ContDiff ℝ 1 (ratio h g) :=
  H.volume.div G.volume (fun x => (Real.sqrt_pos.mpr (G.pos x)).ne')

theorem ratio_deriv (i : Axis) (x : Space3) :
    partialD (ratio h g) i x = ratio h g x * ∑ l, connection h g x l i l := by
  let v := fun y => Real.sqrt (g y).det
  have hv (y : Space3) : v y ≠ 0 := (Real.sqrt_pos.mpr (G.pos y)).ne'
  have he : (fun y => ratio h g y * v y) = fun y => Real.sqrt (h y).det :=
    funext fun y => div_mul_cancel₀ _ (hv y)
  have hd := partialD_mul (f := ratio h g) (g := v)
    ((ratio_smooth H G).differentiable one_ne_zero x) (G.volume.differentiable one_ne_zero x) i
  rw [he, partialD_volume (H.smooth.of_le (by decide)) H.symm H.pos] at hd
  have hV : partialD v i x = v x * ∑ l, gamma3 g x l i l :=
    partialD_volume (G.smooth.of_le (by decide)) G.symm G.pos i x
  rw [hV, ← congrFun he x] at hd
  simp only [connection, Finset.sum_sub_distrib]
  apply mul_left_cancel₀ (hv x)
  linear_combination -hd

theorem flux_smooth : Current (flux h g) := by
  have hd := densInv_smooth H.smooth H.pos
  have hg (a i j : Axis) : ContDiff ℝ 1 (fun y => connection h g y a i j) :=
    (christ_smooth H.smooth H.pos i a j).sub (christ_smooth G.smooth G.pos i a j)
  exact fun k => (ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hd i j).mul (hg k i j)).sub
    (ContDiff.sum fun i _ => ContDiff.sum fun j _ => (hd i k).mul (hg j i j))

theorem lapseTensor_smooth : MatSmooth 1 (lapseTensor h g) := by
  have hd := densInv_smooth G.smooth G.pos
  exact fun i j => (((densInv_smooth H.smooth H.pos) i j).sub (hd i j)).add
    (((ratio_smooth H G).sub contDiff_const).mul (hd i j))

private theorem tensor_deriv (i k : Axis) (x : Space3) :
    matD (lapseTensor h g) i x i k =
      matD (densInv h) i x i k - matD (densInv g) i x i k +
      (ratio h g x - 1) * matD (densInv g) i x i k +
      densInv g x i k * (ratio h g x * ∑ j, connection h g x j i j) := by
  let u := fun y => ratio h g y - 1
  have hu : ContDiff ℝ 1 u := (ratio_smooth H G).sub contDiff_const
  have hh := densInv_smooth H.smooth H.pos
  have hg := densInv_smooth G.smooth G.pos
  have hU : MatSmooth 1 (fun y => u y • densInv g y) := fun a b => hu.mul (hg a b)
  have he : partialD u i x = ratio h g x * ∑ j, connection h g x j i j := by
    rw [← ratio_deriv H G]
    simp only [u, partialD, fderiv_sub_const]
  unfold lapseTensor
  rw [matD_add (hh.sub hg) hU, matD_sub hh hg, Matrix.add_apply, Matrix.sub_apply]
  change _ + partialD (fun y => u y * densInv g y i k) i x = _
  rw [partialD_mul (hu.differentiable one_ne_zero x) (hg.differentiable le_rfl i k x),
    he, ← add_assoc]
  rfl

theorem tensor_div (k : Axis) (x : Space3) :
    (∑ i, matD (lapseTensor h g) i x i k) = -flux h g k x -
      (∑ i, ∑ j, lapseTensor h g x i j * gamma3 g x k i j) - traceTerm h g k x := by
  have hd : (∑ i, (ratio h g x - 1) * matD (densInv g) i x i k) =
      (ratio h g x - 1) * -(∑ i, ∑ j, densInv g x i j * gamma3 g x k i j) := by
    rw [← Finset.mul_sum, G.density_div]
  simp only [tensor_deriv H G, Finset.sum_add_distrib, Finset.sum_sub_distrib, hd,
    H.density_div, G.density_div]
  have hs : (∑ i, densInv g x i k * (ratio h g x * ∑ j, connection h g x j i j)) =
      ∑ i, ratio h g x * densInv g x i k * ∑ j, connection h g x j i j :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hs]
  simp only [lapseTensor, flux, traceTerm, connFlux, defect, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, connection, Finset.mul_sum, sub_mul, add_mul, mul_sub,
    mul_assoc, mul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

end CurvatureChange
end QG.Geometry
