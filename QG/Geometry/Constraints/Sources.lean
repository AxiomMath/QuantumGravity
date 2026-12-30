import QG.Geometry.Constraints.Kernel
import QG.Geometry.Constraints.Energy

/-! The two exact source equations. The momentum tensor has density
weight one, so only one Christoffel term survives in the divergence. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

variable {c : Constants} {z : Label} {p : Potentials}

def vectorSource (c : Constants) (z : Label) (p : Potentials) (i : Axis) (x : Space3) :=
  let h := metric c z p
  let P := piTensor c z p
  (∑ k, ∑ l, gamma3 h x i k l * P x k l) * (-1) +
    z.2.2 x * (∑ j, (h x)⁻¹ i j * partialD z.1.2 j x) / 2

theorem piTensor_longitudinal (c : Constants) (z : Label) (p : Potentials) (i j : Axis) :
    (fun x => piTensor c z p x i j) =
      fun x => c.kappa⁻¹ * z.2.1.val i j x + longitudinal p.Y i j x := by
  funext x
  simp only [piTensor, Matrix.of_apply, longitudinal, divergence]
  ring

theorem longitudinal_diff {Y : Vector3} (hs : ∀ i, ContDiff ℝ 2 (Y i)) (i j : Axis) :
    Differentiable ℝ (longitudinal Y i j) := by
  have hd (a b : Axis) := (partialD_smooth (m := 1) (hs a) b).differentiable one_ne_zero
  exact ((hd j i).fun_add (hd i j)).fun_sub
    (((divergence_smooth hs).differentiable one_ne_zero).const_mul _)

theorem divergence_piTensor (c : Constants) (z : Label)
    (hs : ∀ i, ContDiff ℝ 2 (p.Y i)) (i : Axis) (x : Space3) :
    ∑ k, entryD (piTensor c z p) k i k x = vectorLap p.Y i x := by
  have he (k : Axis) : entryD (piTensor c z p) k i k x =
      c.kappa⁻¹ * partialD (z.2.1.val i k) k x + partialD (longitudinal p.Y i k) k x := by
    rw [entryD, piTensor_longitudinal]
    have hq : DifferentiableAt ℝ (z.2.1.val i k) x := SchwartzMap.differentiableAt _
    have hf := hq.const_mul c.kappa⁻¹
    rw [partialD, fderiv_fun_add hf (longitudinal_diff hs i k x), add_apply]
    exact congrArg (· + partialD (longitudinal p.Y i k) k x)
      (congrFun (partialD_scale _ _ _) x)
  have htt : (∑ k, partialD (z.2.1.val i k) k x) = 0 := by
    simpa only [(tt_spec z.2.1).1 i] using (tt_spec z.2.1).2.2 i x
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, htt, mul_zero, zero_add]
  exact longitudinal_div hs i x

theorem unlower {h : Mat3} (hu : IsUnit h.det) (u : Axis → ℝ) (i : Axis) :
    (∑ j, h⁻¹ i j * ∑ k, h j k * u k) = u i := by
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hu]
  simp [Matrix.one_apply]

theorem constrained_vector (hc : Constraints c z p) (hs : ∀ i, ContDiff ℝ 2 (p.Y i))
    (i : Axis) (x : Space3) : vectorLap p.Y i x = vectorSource c z p i x := by
  let h := metric c z p
  let P := piTensor c z p
  let d := fun j => ∑ k, (entryD P k j k x + ∑ l, gamma3 h x j k l * P x k l)
  have hd (j : Axis) : (∑ k, h x j k * d k) = z.2.2 x * partialD z.1.2 j x / 2 := by
    change (∑ k, metric c z p x j k * ∑ r, (partialD (fun y => piTensor c z p y k r) r x +
      ∑ l, gamma3 (metric c z p) x k r l * piTensor c z p x r l)) = _
    linear_combination -1/2 * (hc x).2.2 j
  have he := unlower (isUnit_iff_ne_zero.mpr (metric_det_pos hc x).ne') d i
  change (∑ j, (h x)⁻¹ i j * (∑ k, h x j k * d k)) = _ at he
  simp only [hd, ← mul_div_assoc, ← Finset.sum_div, mul_left_comm _ (z.2.2 x), ← Finset.mul_sum] at he
  dsimp only [d, P] at he
  rw [Finset.sum_add_distrib, divergence_piTensor c z hs] at he
  unfold vectorSource
  dsimp only [h] at he
  linear_combination -he

namespace PlaneBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {C : Chart c} {L : E →ₗ[ℝ] Label} (H : PlaneBounds C L)
include H

theorem vector_source_profile (n : ℕ) (i : Axis) :
    Profile n 14 (fun y => vectorSource c (L y) (C.solve (L y)) i) := by
  unfold vectorSource
  apply Profile.add
  · exact (Profile.sum _ fun k _ => Profile.sum _ fun l _ =>
      (H.gamma n i k l).mul (H.momentum n k l)).mul_right (Profile.const _ _)
  · exact ((profile_pi L n 7).mul (Profile.sum _ fun j _ =>
      (H.inverse n i j).mul_left ((profile_phi L (n+1) 3).diff j))).div_const _

theorem vector_laplacian (n : ℕ) (i : Axis) :
    Profile n 14 (fun y => vectorLap (C.solve (L y)).Y i) := by
  apply (H.vector_source_profile n i).congr
  filter_upwards [smallData_plane L C.radii.1] with y hy
  have hs (j : Axis) : ContDiff ℝ 2 ((C.solve (L y)).Y j) := by
    simpa using (C.branch _ hy).1.2.1 j 2
  exact funext fun x => (constrained_vector (C.branch _ hy).2.2.1 hs i x).symm

end PlaneBounds
end QG.Geometry
