import QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorCoefficients
import QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorFreeJets

/-! No-loss order-six remainder after freezing the principal scalar
part of the actual Hamiltonian generator at a radial centre. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open private det_smooth inverse_differentiableAt from QG.Scalar.Geometry.Spacetime.MetricSecondJetLimit

private theorem partialD_add {f g : Function3} {x : Space3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Axis) :
    partialD (f + g) i x = partialD f i x + partialD g i x := by
  simp only [partialD, fderiv_add hf hg, _root_.add_apply]


private theorem partialD_product {f g : Function3} {x : Space3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Axis) :
    partialD (f * g) i x = partialD f i x * g x + f x * partialD g i x := by
  exact (partialD_mul hf hg i).trans (by ring)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace SelectedScalarDirection
variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

abbrev gen (r : SelectedScalarDirection A K C) (s : ℝ) (x : Space3) :=
  Hamiltonian.generator units (Energy.data (r.free s)) (Energy.potentials (r.aux s))
    (r.lapse s) (r.shift s) x

private theorem gen_phi_gradient (r : SelectedScalarDirection A K C) {s : ℝ}
    (hs : Energy.Stationary units (r.free s) 0 (r.aux s)) (x : Space3) (k : Axis) :
    partialD (fun y => (r.gen s y).phi) k x =
      partialD (r.scalarTimeCoeff s) k x * velocity (r.free s) sc x +
      r.scalarTimeCoeff s x * partialD (velocity (r.free s) sc) k x +
      ∑ i, (partialD (r.shift s i) k x * partialD (position (r.free s) sc) i x +
        r.shift s i x * partialD (partialD (position (r.free s) sc) i) k x) := by
  have hr := Energy.regularPoint_of_stationary hs (r.free_smooth s)
  have hMetric : MatSmooth 1 (r.metric s) :=
    fun i j => (hr.metric i j).of_le (by norm_num)
  have hV (i : Axis) : DifferentiableAt ℝ (r.shift s i) x :=
    (hr.v i).differentiable one_ne_zero x
  have hPi := (velocity_smooth_order (r.free_smooth s) sc 1).differentiable one_ne_zero x
  have hPhi (i : Axis) := (partialD_smooth (m := 1) (position_smooth_order (r.free_smooth s) sc 2) i)
    |>.differentiable one_ne_zero x
  have hA : DifferentiableAt ℝ (r.scalarTimeCoeff s) x :=
    ((contDiff_const.add hr.n).differentiable one_ne_zero x).mul
      ((((det_smooth hMetric).differentiable one_ne_zero x).sqrt
        (hr.positive x).det_pos.ne').inv (Real.sqrt_pos.mpr (hr.positive x).det_pos).ne')
  have he : (fun y => (r.gen s y).phi) =
      fun y => r.scalarTimeCoeff s y * velocity (r.free s) sc y +
        ∑ i, r.shift s i y * partialD (position (r.free s) sc) i y := by
    funext y
    change r.lapse s y * (velocity (r.free s) sc y / Real.sqrt (r.metric s y).det) + _ = _
    rw [div_eq_mul_inv, mul_comm (velocity (r.free s) sc y), ← mul_assoc]
    rfl
  rw [he]
  let F : ScalarModel.Vector3 := fun i y => r.shift s i y * partialD (position (r.free s) sc) i y
  have hF (i : Axis) : DifferentiableAt ℝ (F i) x := (hV i).mul (hPhi i)
  have hSum := DifferentiableAt.fun_sum (u := Finset.univ) fun i _ => hF i
  change partialD ((r.scalarTimeCoeff s * velocity (r.free s) sc) + (fun y => ∑ i, F i y)) k x = _
  rw [partialD_add (hA.mul hPi) hSum, partialD_product hA hPi,
    partialD_sum _ (fun i _ => hF i)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => partialD_product (hV i) (hPhi i) k

private theorem gen_pi_split (r : SelectedScalarDirection A K C) {s : ℝ}
    (hs : Energy.Stationary units (r.free s) 0 (r.aux s)) (x : Space3) :
    (r.gen s x).pi =
      ∑ i, ((∑ j, (partialD (r.scalarFluxCoeff s i j) i x *
          partialD (position (r.free s) sc) j x +
        r.scalarFluxCoeff s i j x * partialD (partialD (position (r.free s) sc) j) i x)) +
        partialD (r.shift s i) i x * velocity (r.free s) sc x +
        r.shift s i x * partialD (velocity (r.free s) sc) i x) := by
  have hr := Energy.regularPoint_of_stationary hs (r.free_smooth s)
  have hMetric : MatSmooth 1 (r.metric s) :=
    fun i j => (hr.metric i j).of_le (by norm_num)
  have hV (i : Axis) : DifferentiableAt ℝ (r.shift s i) x :=
    (hr.v i).differentiable one_ne_zero x
  have hPi := (velocity_smooth_order (r.free_smooth s) sc 1).differentiable one_ne_zero x
  have hPhi (j : Axis) := ((partialD_smooth (m := 1)
    (position_smooth_order (r.free_smooth s) sc 2) j).differentiable one_ne_zero x)
  have hD (i j : Axis) : DifferentiableAt ℝ (r.scalarFluxCoeff s i j) x :=
    ((((contDiff_const.add hr.n).differentiable one_ne_zero x).mul
      (((det_smooth hMetric).differentiable one_ne_zero x).sqrt (hr.positive x).det_pos.ne')).mul
      (inverse_differentiableAt hMetric (hr.positive x).det_pos.ne' i j))
  have he (i : Axis) :
      Hamiltonian.scalarFlow (r.metric s) (Energy.data (r.free s)) (r.lapse s) (r.shift s) i =
      (fun y => ∑ j, (r.scalarFluxCoeff s i j * partialD (position (r.free s) sc) j) y) +
        r.shift s i * velocity (r.free s) sc := by
    funext y
    simp only [Hamiltonian.scalarFlow, densInv, Matrix.smul_apply, smul_eq_mul,
      scalarFluxCoeff, Energy.data, Pi.add_apply, Pi.mul_apply, Finset.mul_sum, mul_assoc]
  change (∑ i, partialD (Hamiltonian.scalarFlow (r.metric s) (Energy.data (r.free s))
    (r.lapse s) (r.shift s) i) i x) = _
  simp only [he]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hF (j : Axis) := (hD i j).mul (hPhi j)
  have hSum := DifferentiableAt.fun_sum (u := Finset.univ) fun j _ => hF j
  rw [partialD_add hSum ((hV i).mul hPi), partialD_product (hV i) hPi,
    partialD_sum _ (fun j _ => hF j), add_assoc]
  congr 1
  exact Finset.sum_congr rfl fun j _ => partialD_product (hD i j) (hPhi j) i

theorem gen_scalar_config_remainder (hK : IsCompact K) (hC : 0 ≤ C) (k : Axis) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s x =>
      partialD (fun y => (r.gen s y).phi) k x -
        r.scalarTimeCoeff 0 x * partialD (velocity (r.free s) sc) k x -
        ∑ i, r.shift 0 i x * partialD (partialD (position (r.free s) sc) k) i x) := by
  have h1 := (time_coeff_gradient_ray (A := A) hK hC k).mul weight_nonneg (free_velocity_ray hK sc)
  have h2 := (time_coeff_ray (A := A) hK hC).sub_base_mul weight_nonneg
    (scalar_velocity_gradient_base hK k)
    (fun r x => (r.free_velocity_word sc [k] x).differentiableAt)
  have h3 (i : Axis) := (aux_gradient_ray (A := A) hK hC (true,some i) k).mul weight_nonneg
    (free_gradient_ray hK sc i)
  have h4 (i : Axis) := (aux_value_ray (A := A) hK hC (true,some i)).sub_base_mul weight_nonneg
    (scalar_position_hessian_base hK k i)
    (fun r x => (r.free_position_word sc [k,i] x).differentiableAt)
  refine ((h1.add h2).add (RateRay.fun_sum Finset.univ (fun i _ => (h3 i).add (h4 i)))).eventuallyEq
    fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  rw [r.gen_phi_gradient hs]
  simp only [Pi.add_apply, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, shift]
  simp_rw [congrFun (partialD_comm (position_smooth_order (r.free_smooth s) sc 2) k _) x]
  ring

theorem gen_scalar_momentum_remainder (hK : IsCompact K) (hC : 0 ≤ C) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s x =>
      (r.gen s x).pi -
        ∑ i, ((∑ j, r.scalarFluxCoeff 0 i j x * partialD (partialD (position (r.free s) sc) j) i x) +
          r.shift 0 i x * partialD (velocity (r.free s) sc) i x)) := by
  have h1 (i j : Axis) := (flux_coeff_gradient_ray (A := A) hK hC i i j).mul weight_nonneg
    (free_gradient_ray hK sc j)
  have h2 (i j : Axis) := (flux_coeff_ray (A := A) hK hC i j).sub_base_mul weight_nonneg
    (scalar_position_hessian_base hK i j)
    (fun r x => (r.free_position_word sc [i,j] x).differentiableAt)
  have h3 (i : Axis) := (aux_gradient_ray (A := A) hK hC (true,some i) i).mul weight_nonneg
    (free_velocity_ray hK sc)
  have h4 (i : Axis) := (aux_value_ray (A := A) hK hC (true,some i)).sub_base_mul weight_nonneg
    (scalar_velocity_gradient_base hK i)
    (fun r x => (r.free_velocity_word sc [i] x).differentiableAt)
  have hh := RateRay.fun_sum Finset.univ (fun i _ =>
    ((RateRay.fun_sum Finset.univ (fun j _ => (h1 i j).add (h2 i j))).add (h3 i)).add (h4 i))
  refine hh.eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  rw [r.gen_pi_split hs]
  simp only [Pi.add_apply, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, shift]
  ring

end SelectedScalarDirection

end QG.Scalar.Geometry.Dirichlet
