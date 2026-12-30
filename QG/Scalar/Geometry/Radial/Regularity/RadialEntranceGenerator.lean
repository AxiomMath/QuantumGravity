import QG.Scalar.Geometry.Radial.Regularity.RadialEntranceCoefficients
import QG.Scalar.Geometry.Radial.Regularity.RadialHighScalarGeneratorRates

/-! Strong entrance-ray regularity of the scalar rows, metric gradients and momentum transport. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet.EntrancePhysical

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open private partialD_add gen_phi_gradient gen_pi_split from QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorRemainder
open private normalCoeff normal_metric_eq normal_differentiability normal_coeff_gradient
  sum_product_deriv from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricNormal
open private metricLie_gradient from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricShift
open private Y long_gradient_formula momentum_gradient_split from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumTransport

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}
  (hK : IsCompact K) (r : SelectedScalarDirection A K C)


include hK

theorem scalar (q : Option Axis) : Rate (HighScalar.scalarRow q r) := by
  have hV := free_scalar_profile r none [] (by simp)
  have hVD (k : Axis) := free_scalar_profile r none [k] (by simp)
  have hQ (i : Axis) := free_scalar_profile r (some i) [] (by simp)
  have hQD (i k : Axis) := free_scalar_profile r (some i) [k] (by simp)
  cases q with
  | some k =>
    have h₁ := (time_coeff_gradient hK r k).mul (hV) Or.inr
    have h₂ := (time_coeff hK r).mul_rate (hVD k)
    have h₃ (i : Axis) := (aux_gradient hK r (true,some i) k).mul (hQ i) Or.inr
    have h₄ (i : Axis) := (aux_value hK r (true,some i)).mul_rate (hQD i k)
    refine ((h₁.add h₂).add (SmoothRay.fun_sum Finset.univ
      (fun i _ => (h₃ i).add (h₄ i)))).eventuallyEq ?_
    filter_upwards [(r.stationary hK).2] with u hu
    intro x
    exact (gen_phi_gradient r hu x k).symm
  | none =>
    have h₁ (i j : Axis) := (flux_coeff_gradient hK r i i j).mul (hQ j) Or.inr
    have h₂ (i j : Axis) := (flux_coeff hK r i j).mul_rate (hQD j i)
    have h₃ (i : Axis) := (aux_gradient hK r (true,some i) i).mul hV Or.inr
    have h₄ (i : Axis) := (aux_value hK r (true,some i)).mul_rate (hVD i)
    have h := SmoothRay.fun_sum Finset.univ (fun i _ =>
      ((SmoothRay.fun_sum Finset.univ (fun j _ => (h₁ i j).add (h₂ i j))).add (h₃ i)).add (h₄ i))
    refine h.eventuallyEq ?_
    filter_upwards [(r.stationary hK).2] with u hu
    intro x
    exact (gen_pi_split r hu x).symm

theorem momentum (i j : Axis) :
    Rate (fun u x => r.momentum u x i j) := by
  have hV := (free_velocity r (tt i j) [] (by simp)).scale units.kappa⁻¹
  have hY (k a : Axis) := aux_gradient hK r (false,some a) k
  have hD := (SmoothRay.fun_sum Finset.univ (fun k _ => hY k k)).scale (2/3 * kr i j)
  apply (((hV.add (hY i j)).add (hY j i)).sub hD).eventuallyEq
  exact .of_forall fun u x => by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [SelectedScalarDirection.momentum, Fields.momentum, Matrix.of_apply,
      Energy.data, Energy.potentials, auxiliarySlot, div_eq_mul_inv, spatialDerivative, List.foldr_nil]
    ring

theorem momentum_gradient (k i j : Axis) :
    Rate (fun u x => entryD (r.momentum u) k i j x) := by
  have hV := (free_velocity r (tt i j) [k] (by simp)).scale units.kappa⁻¹
  have hY (a b : Axis) := aux_second hK r (false,some a) k b
  have hL := ((hY i j).add (hY j i)).sub
    ((SmoothRay.fun_sum Finset.univ (fun l _ => hY l l)).scale (2/3 * kr i j))
  refine (hV.add hL).eventuallyEq ?_
  filter_upwards [(r.stationary hK).2] with u hu
  intro x
  rw [momentum_gradient_split r hu k i j x]
  let Z (l : Axis) := auxiliarySlot (r.aux u) (false,some l)
  change _ = units.kappa⁻¹ * partialD (velocity (r.free u) (tt i j)) k x +
    partialD (longitudinal Z i j) k x
  rw [long_gradient_formula Z (fun l => (hu.regular _ (auxiliarySlot_mem _ (false,some l))).1 2)]
  rfl

theorem momentum_transport (i j : Axis) :
    Rate (fun u x => Hamiltonian.momentumLie (r.momentum u) (r.shift u) x i j) := by
  have hV (k : Axis) := aux_value hK r (true,some k)
  have hVD (k a : Axis) := aux_gradient hK r (true,some k) a
  have hP := momentum hK r
  refine (SmoothRay.fun_sum Finset.univ fun k _ =>
    ((((hV k).mul_rate (momentum_gradient hK r k i j)).add
      ((hVD k k).mul (hP i j) Or.inr)).sub
      ((hP k j).mul (hVD i k) Or.inr)).sub
      ((hP i k).mul (hVD j k) Or.inr)).eventuallyEq ?_
  exact .of_forall fun u x => by rfl

private theorem tensor_normal_coefficient (i j k l : Axis) :
    Coeff (fun u => normalCoeff r u i j k l) := by
  have hH := metric_value hK r
  have hA := (hH i k).mul (hH l j) False.elim
  have hB := ((hH i j).mul (hH k l) False.elim).scale (-1/2)
  refine (((time_coeff hK r).mul (hA.add hB) False.elim).scale
    (2 * units.gamma / units.kappa)).eventuallyEq (.of_forall fun u x => ?_)
  change _ = (2 * units.gamma / units.kappa) * (r.scalarTimeCoeff u x *
    (r.metric u x i k * r.metric u x l j - (1/2) * (r.metric u x i j * r.metric u x k l)))
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.add_apply, smul_eq_mul]
  ring

private theorem tensor_normal_coefficient_gradient (a i j k l : Axis) :
    Rate (fun u => partialD (normalCoeff r u i j k l) a) := by
  have hH := metric_value hK r
  have hD := metric_gradient hK r a
  have hW := time_coeff hK r
  have hWd := time_coeff_gradient hK r a
  have h₁ := hWd.mul_coefficient (((hH i k).mul (hH l j) False.elim).add
    (((hH i j).mul (hH k l) False.elim).scale (-1/2)))
  have h₂ b c d e := ((hD b c).mul_coefficient (hH d e)).add
    ((hH b c).mul_rate (hD d e))
  refine ((h₁.add (hW.mul_rate ((h₂ i k l j).sub
    ((h₂ i j k l).scale (1/2))))).scale (2 * units.gamma / units.kappa)).eventuallyEq
      ?_
  filter_upwards [(r.stationary hK).2] with u hu
  intro x
  rw [normal_coeff_gradient r hu a i j k l x]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, matD_apply, entryD]
  ring

private theorem tensor_normal_gradient (a i j : Axis) :
    Rate (fun u =>
      partialD (fun y => units.kappa⁻¹ *
        (r.lapse u y * Hamiltonian.speed units.gamma (r.metric u y) (r.momentum u y) i j)) a) := by
  have hCo := tensor_normal_coefficient hK r i j
  have hCoD := tensor_normal_coefficient_gradient hK r a i j
  have hP := momentum hK r
  have hPD := momentum_gradient hK r a
  have h := SmoothRay.fun_sum Finset.univ fun k _ => SmoothRay.fun_sum Finset.univ fun l _ =>
    ((hCoD k l).mul (hP k l) Or.inr).add ((hCo k l).mul_rate (hPD k l))
  refine h.eventuallyEq ?_
  filter_upwards [(r.stationary hK).2] with u hu
  intro x
  obtain ⟨hW,hM⟩ := normal_differentiability r hu x
  have hF (k l : Axis) : DifferentiableAt ℝ (normalCoeff r u i j k l) x :=
    (hW.mul (((hM i k).mul (hM l j)).sub (((hM i j).mul (hM k l)).const_mul _))).const_mul _
  have hY k := (hu.regular _ (auxiliarySlot_mem _ (false,some k))).1 2
  have hG (k l : Axis) : DifferentiableAt ℝ (fun y => r.momentum u y k l) x := by
    rw [show (fun y => r.momentum u y k l) = (units.kappa⁻¹ • velocity (r.free u) (tt k l)) +
        longitudinal (Y r u) k l from funext fun y => by
      simp only [SelectedScalarDirection.momentum, Fields.momentum, Matrix.of_apply,
        Energy.data, Energy.potentials, longitudinal, divergence, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, div_eq_mul_inv, Y]
      ring]
    have hπ := (velocity_smooth_order (r.free_smooth u) (tt k l) 1).differentiable one_ne_zero x
    exact (hπ.const_smul _).add (longitudinal_diff hY k l x)
  change
    (∑ k, ∑ l, (partialD (normalCoeff r u i j k l) a x * r.momentum u x k l +
      normalCoeff r u i j k l x * partialD (fun y => r.momentum u y k l) a x)) =
    partialD (fun y => units.kappa⁻¹ * (r.lapse u y *
      Hamiltonian.speed units.gamma (r.metric u y) (r.momentum u y) i j)) a x
  simp_rw [normal_metric_eq r u i j]
  exact (sum_product_deriv hF hG a).symm

private theorem tensor_shift_gradient (a i j : Axis) :
    Rate (fun u =>
      partialD (fun y => Hamiltonian.metricLie (r.metric u) (r.shift u) y i j) a) := by
  have hV k := aux_value hK r (true,some k)
  have hVd b k := aux_gradient hK r (true,some k) b
  have hVdd b k := aux_second hK r (true,some k) a b
  have hM := metric_value hK r
  have hMd := metric_gradient hK r
  have h := SmoothRay.fun_sum Finset.univ fun k _ =>
    ((((((hVd a k).mul (hMd k i j) Or.inr).add
      ((hV k).mul_rate (metric_word hK r [a,k] (by simp) (by simp) i j))).add
      ((hMd a k j).mul (hVd i k) Or.inr)).add
      ((hM k j).mul_rate (hVdd i k))).add
      ((hMd a i k).mul (hVd j k) Or.inr)).add ((hM i k).mul_rate (hVdd j k))
  refine h.eventuallyEq ?_
  filter_upwards [(r.stationary hK).2, r.metric_smooth_near hK] with u hu hSmooth
  intro x
  exact (metricLie_gradient r hu (hSmooth 2) a i j x).symm

theorem tensor_metric_gradient (a i j : Axis) :
    Rate (fun u => partialD (fun y => units.kappa⁻¹ * (r.gen u y).metric i j) a) := by
  refine ((tensor_normal_gradient hK r a i j).add
    ((tensor_shift_gradient hK r a i j).scale units.kappa⁻¹)).eventuallyEq ?_
  filter_upwards [(r.stationary hK).2, r.metric_smooth_near hK] with s hs hm
  intro x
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
      simp only [SelectedScalarDirection.momentum, Fields.momentum, Matrix.of_apply, Energy.data, Energy.potentials,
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
  symm
  rw [he, partialD_add hS (((hL.differentiable one_ne_zero) x).const_mul _)]
  rw [congrFun (partialD_scale units.kappa⁻¹
    (fun y => Hamiltonian.metricLie (r.metric s) (r.shift s) y i j) a) x]
  rfl

end QG.Scalar.Geometry.Dirichlet.EntrancePhysical
