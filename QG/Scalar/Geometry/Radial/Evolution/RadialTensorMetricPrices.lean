import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricNormal
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricShift

/-! The native metric gradient with the canonical tensor wave weights.
The only exceptional term is the frozen shift strain. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open private partialD_add from QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorRemainder
open private normal_differentiability normal_metric_eq from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricNormal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace SelectedScalarDirection

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private theorem tensor_metric_gradient_split (hK : IsCompact K) (r : SelectedScalarDirection A K C)
    (a i j : Axis) (x : Space3) :
    ∀ᶠ s : ℝ in 𝓝 0,
      partialD (fun y => units.kappa⁻¹ * (r.gen s y).metric i j) a x =
        partialD (fun y => units.kappa⁻¹ *
          (r.lapse s y * Hamiltonian.speed units.gamma (r.metric s y) (r.momentum s y) i j)) a x +
        units.kappa⁻¹ * partialD
          (fun y => Hamiltonian.metricLie (r.metric s) (r.shift s) y i j) a x := by
  filter_upwards [(r.stationary hK).2, r.metric_smooth_near hK] with s hs hm
  have hA (i j : Axis) : ContDiff ℝ 1 (fun y => (r.metric s y) i j) := hm 1 i j
  have hV (k : Axis) : ContDiff ℝ 2 (r.shift s k) :=
    (hs.regular _ (auxiliarySlot_mem _ (true,some k))).1 2
  have hL : ContDiff ℝ 1 (fun y => Hamiltonian.metricLie (r.metric s) (r.shift s) y i j) :=
    ContDiff.sum fun k (_ : k ∈ Finset.univ) =>
      ((((hV k).of_le (by norm_num)).mul (partialD_smooth (hm 2 i j) k)).add
        ((hA k j).mul (partialD_smooth (hV k) i))).add
        ((hA i k).mul (partialD_smooth (hV k) j))
  have hY k := (hs.regular _ (auxiliarySlot_mem _ (false,some k))).1 2
  have hP (k l : Axis) : DifferentiableAt ℝ (fun y => r.momentum s y k l) x := by
    rw [show (fun y => r.momentum s y k l) = (units.kappa⁻¹ • velocity (r.free s) (tt k l)) +
        longitudinal (r.aux s).1.2 k l from funext fun y => by
      simp only [momentum, Fields.momentum, Matrix.of_apply, Energy.data, Energy.potentials,
        longitudinal, divergence, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring]
    have hπ := (velocity_smooth_order (r.free_smooth s) (tt k l) 1).differentiable one_ne_zero x
    exact (hπ.const_smul _).add (longitudinal_diff hY k l x)
  have hS : DifferentiableAt ℝ (fun y => units.kappa⁻¹ *
      (r.lapse s y * Hamiltonian.speed units.gamma (r.metric s y) (r.momentum s y) i j)) x := by
    simp_rw [normal_metric_eq r s i j]
    obtain ⟨hW,hM⟩ := normal_differentiability r hs x
    exact DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun l _ =>
      ((hW.mul (((hM i k).mul (hM l j)).sub (((hM i j).mul (hM k l)).const_mul _))).const_mul _)
        |>.mul (hP k l)
  have he :
      (fun y => units.kappa⁻¹ * (r.gen s y).metric i j) =
      (fun y => units.kappa⁻¹ *
        (r.lapse s y * Hamiltonian.speed units.gamma (r.metric s y) (r.momentum s y) i j)) +
      (fun y => units.kappa⁻¹ * Hamiltonian.metricLie (r.metric s) (r.shift s) y i j) := by
    funext y
    change units.kappa⁻¹ * (_ + _) = _ * _ + _ * _
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  rw [he, partialD_add hS (((hL.differentiable one_ne_zero) x).const_mul _)]
  rw [congrFun (partialD_scale units.kappa⁻¹
    (fun y => Hamiltonian.metricLie (r.metric s) (r.shift s) y i j) a) x]

theorem tensor_metric_remainder (hK : IsCompact K) (hC : 0 ≤ C) (a i j : Axis) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s x =>
      partialD (fun y => units.kappa⁻¹ * (r.gen s y).metric i j) a x -
      radialPrincipalWeight A r.t x (tt i j) none * partialD (velocity (r.free s) (tt i j)) a x -
      (∑ k, (A.a r.t).2.2 k x * partialD (partialD (position (r.free s) (tt i j)) k) a x) -
      units.kappa⁻¹ * (r.frozenConformal x * (partialD (partialD (r.shift s j) i) a x +
        partialD (partialD (r.shift s i) j) a x))) := by
  refine ((tensor_metric_normal_remainder (A := A) hK hC a i j).add
    ((tensor_metric_shift_remainder hK hC a i j).scale units.kappa⁻¹)).eventuallyEq
      fun r x => ?_
  filter_upwards [r.tensor_metric_gradient_split hK a i j x] with s hs
  rw [hs]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [(kappa_pos units).ne']
  ring

end SelectedScalarDirection

end QG.Scalar.Geometry.Dirichlet
