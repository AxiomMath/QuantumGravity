import QG.Geometry.Constraints.Remainder
import QG.Geometry.Constraints.Wall

/-! The Hamiltonian constraint upgrades the decay of the scalar
curvature and of Δu. This supplies the energy part of AnalyticData in
the same germ as every contraction. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

/-- D₀ from Volume I, before using the constraint. -/
def kinetic (c : Constants) (z : Label) (p : Potentials) (x : Space3) : ℝ :=
  let h := metric c z p x
  let P := piTensor c z p x
  let v := Real.sqrt h.det
  let a := fun i => partialD z.1.2 i x
  c.gamma / v * (dot3 P (h * P * h) - (dot3 h P)^2 / 2) +
    z.2.2 x ^ 2 / (2 * v) + v / 2 * (∑ i, ∑ j, h⁻¹ i j * a i * a j)

def curvatureVolume (h : Metric3) (x : Space3) := Real.sqrt (h x).det * scalar3 h x

def curvatureRemainder (h : Metric3) (x : Space3) :=
  curvatureVolume h x - ∑ i, flatRicci h i i x

def scalarSource (c : Constants) (z : Label) (p : Potentials) (x : Space3) :=
  c.gamma / 2 * kinetic c z p x - curvatureRemainder (metric c z p) x / 2

variable {c : Constants} {z : Label} {p : Potentials}

theorem constrained_curvature (hc : Constraints c z p) (x : Space3) :
    curvatureVolume (metric c z p) x = c.gamma * kinetic c z p x := by
  have he : kinetic c z p x = Real.sqrt (metric c z p x).det / c.gamma *
      scalar3 (metric c z p) x := by
    unfold kinetic
    linear_combination (hc x).2.1
  rw [he, ← mul_assoc, mul_div_cancel₀ _ (gamma_pos c).ne']
  rfl

theorem constrained_source (hc : Constraints c z p) (hu : ContDiff ℝ 2 p.u) (x : Space3) :
    scalarSource c z p x = -grad2 p.u x := by
  rw [scalarSource, curvatureRemainder, constrained_curvature hc, linear_curvature c z hu]
  ring

theorem adm_source (hc : Constraints c z p) (hu : ContDiff ℝ 2 p.u) :
    adm c p = 2 / c.gamma * ∫ x, scalarSource c z p x := by
  simp_rw [constrained_source hc hu, integral_neg, adm]
  ring

namespace PlaneBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {C : Chart c} {L : E →ₗ[ℝ] Label} (H : PlaneBounds C L)
include H

theorem kinetic_profile (n : ℕ) :
    Profile n 14 (fun y => kinetic c (L y) (C.solve (L y))) := by
  have ha (i : Axis) := (profile_phi L (n+1) 3).diff i
  unfold kinetic
  simp only [pow_two, div_eq_mul_inv, mul_inv_rev]
  apply Profile.add
  · apply Profile.add
    · apply ((Profile.const _ c.gamma).mul_left (H.inv_volume n)).mul_left
      apply Profile.sub
      · unfold dot3
        exact Profile.sum _ fun i _ => Profile.sum _ fun j _ =>
          (H.momentum n i j).mul (H.lower n i j)
      · exact ((H.trace n).mul (H.trace n)).mul_right (Profile.const _ _)
    · exact ((profile_pi L n 7).mul (profile_pi L n 7)).mul_right
        ((H.inv_volume n).mul_right (Profile.const _ _))
  · apply ((H.volume_form n).mul_right (Profile.const _ _)).mul_left
    exact Profile.sum _ fun i _ => Profile.sum _ fun j _ =>
      ((H.inverse n i j).mul_left (ha i)).mul (ha j)

theorem curvature_volume (n : ℕ) :
    Profile n 14 (fun y => curvatureVolume (metric c (L y) (C.solve (L y)))) := by
  apply ((Profile.const _ c.gamma).mul_left (H.kinetic_profile n)).congr
  filter_upwards [smallData_plane L C.radii.1] with y hy
  exact funext fun x => (constrained_curvature (C.branch _ hy).2.2.1 x).symm

theorem scalar_curvature (n : ℕ) :
    Profile n 14 (fun y => scalar3 (metric c (L y) (C.solve (L y)))) := by
  apply ((H.inv_volume n).mul_left (H.curvature_volume n)).congr
  filter_upwards [smallData_plane L C.radii.1] with y hy
  funext x
  have hv := Real.sqrt_pos.mpr (metric_det_pos (C.branch _ hy).2.2.1 x)
  exact inv_mul_cancel_left₀ hv.ne' _

theorem laplacian (n : ℕ) :
    Profile n 14 (fun y => grad2 (C.solve (L y)).u) := by
  apply (((H.scalar_error n).sub (H.scalar_curvature n)).div_const 2).congr
  filter_upwards [smallData_plane L C.radii.1] with y hy
  funext x
  have hu : ContDiff ℝ 2 (C.solve (L y)).u := by simpa using (C.branch _ hy).1.1 2
  rw [scalarError, linear_curvature c _ hu]
  ring

theorem curvature_integral :
    (∀ᶠ y in 𝓝 0, Integrable (curvatureVolume (metric c (L y) (C.solve (L y))))) ∧
    AnalyticAt ℝ (fun y => ∫ x, curvatureVolume (metric c (L y) (C.solve (L y))) x) 0 :=
  (H.curvature_volume 0).bound.integral (by decide)

theorem energy : AnalyticAt ℝ (fun y => C.energy (L y)) 0 :=
  analyticAt_const.fun_mul ((H.laplacian 0).bound.integral (by decide)).2

end PlaneBounds

/-- A single regularity statement on the four potentials works for
every series, every degree and every wall on this resolution. -/
theorem analytic_data {g s : ℕ} {B : Resolution g s} {C : Chart c}
    (H : PlaneBounds C (liftLinear B)) (b : Series) : AnalyticData C b B := by
  refine ⟨H.energy, smallData_lift B C.radii.1, fun j a ha => H.integral a.2 ?_⟩
  by_contra! hj
  rw [b.protect j (by omega)] at ha
  exact List.not_mem_nil ha

end QG.Geometry
