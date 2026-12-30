import QG.Scalar.Geometry.Radial.Regularity.RadialRateZeroCoefficients
import QG.Scalar.Geometry.Radial.Regularity.RadialHighScalarGeneratorRates

/-! Continuous L² rates for the literal scalar rows, metric gradients and momentum transport. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet.RateContinuity

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open private gen_phi_gradient gen_pi_split from QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorRemainder
open private normalCoeff normal_metric_eq normal_differentiability normal_coeff_gradient
  sum_product_deriv from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricNormal
open private metricLie_gradient from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricShift
open private tensor_metric_gradient_split from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricPrices
open private Y long_gradient_formula momentum_gradient_split from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumTransport

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ} {t : ℝ} {w : Amp}
  (hK : IsCompact K) (D : LocalDirections A K C t w)

local notation "R" => D.direction

include hK

theorem scalar (q : Option Axis) : Rate t (fun s => HighScalar.scalarRow q (R s)) := by
  have hV := free_scalar_profile D none [] (by simp)
  have hVD (k : Axis) := free_scalar_profile D none [k] (by simp)
  have hQ (i : Axis) := free_scalar_profile D (some i) [] (by simp)
  have hQD (i k : Axis) := free_scalar_profile D (some i) [k] (by simp)
  cases q with
  | some k =>
    have h₁ := (time_coeff_gradient hK D k).mul (hV) Or.inr
    have h₂ := (time_coeff hK D).mul_rate (hVD k)
    have h₃ (i : Axis) := (aux_gradient hK D (true,some i) k).mul (hQ i) Or.inr
    have h₄ (i : Axis) := (aux_value hK D (true,some i)).mul_rate (hQD i k)
    refine ((h₁.add h₂).add (ContinuousPhysicalRay.fun_sum Finset.univ
      (fun i _ => (h₃ i).add (h₄ i)))).eventuallyEq (.of_forall fun s x => ?_)
    filter_upwards [((R s).stationary hK).2] with u hu
    exact (gen_phi_gradient (R s) hu x k).symm
  | none =>
    have h₁ (i j : Axis) := (flux_coeff_gradient hK D i i j).mul (hQ j) Or.inr
    have h₂ (i j : Axis) := (flux_coeff hK D i j).mul_rate (hQD j i)
    have h₃ (i : Axis) := (aux_gradient hK D (true,some i) i).mul hV Or.inr
    have h₄ (i : Axis) := (aux_value hK D (true,some i)).mul_rate (hVD i)
    have h := ContinuousPhysicalRay.fun_sum Finset.univ (fun i _ =>
      ((ContinuousPhysicalRay.fun_sum Finset.univ (fun j _ => (h₁ i j).add (h₂ i j))).add (h₃ i)).add (h₄ i))
    refine h.eventuallyEq (.of_forall fun s x => ?_)
    filter_upwards [((R s).stationary hK).2] with u hu
    exact (gen_pi_split (R s) hu x).symm

theorem momentum (i j : Axis) :
    Rate t (fun s u x => (R s).momentum u x i j) := by
  have hV := (free_velocity D (tt i j) [] (by simp)).scale units.kappa⁻¹
  have hY (k a : Axis) := aux_gradient hK D (false,some a) k
  have hD := (ContinuousPhysicalRay.fun_sum Finset.univ (fun k _ => hY k k)).scale (2/3 * kr i j)
  apply (((hV.add (hY i j)).add (hY j i)).sub hD).eventuallyEq
  exact .of_forall fun s x => .of_forall fun u => by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp only [SelectedScalarDirection.momentum, Fields.momentum, Matrix.of_apply,
      Energy.data, Energy.potentials, auxiliarySlot, div_eq_mul_inv, spatialDerivative, List.foldr_nil]
    ring

theorem momentum_gradient (k i j : Axis) :
    Rate t (fun s u x => entryD ((R s).momentum u) k i j x) := by
  have hV := (free_velocity D (tt i j) [k] (by simp)).scale units.kappa⁻¹
  have hY (a b : Axis) := aux_second hK D (false,some a) k b
  have hL := ((hY i j).add (hY j i)).sub
    ((ContinuousPhysicalRay.fun_sum Finset.univ (fun l _ => hY l l)).scale (2/3 * kr i j))
  refine (hV.add hL).eventuallyEq (.of_forall fun s x => ?_)
  let r := R s
  filter_upwards [(r.stationary hK).2] with u hu
  rw [momentum_gradient_split r hu k i j x]
  let Z (l : Axis) := auxiliarySlot (r.aux u) (false,some l)
  change _ = units.kappa⁻¹ * partialD (velocity (r.free u) (tt i j)) k x +
    partialD (longitudinal Z i j) k x
  rw [long_gradient_formula Z (fun l => (hu.regular _ (auxiliarySlot_mem _ (false,some l))).1 2)]
  rfl

theorem momentum_transport (i j : Axis) :
    Rate t (fun s u x => Hamiltonian.momentumLie ((R s).momentum u) ((R s).shift u) x i j) := by
  have hV (k : Axis) := aux_value hK D (true,some k)
  have hVD (k a : Axis) := aux_gradient hK D (true,some k) a
  have hP := momentum hK D
  refine (ContinuousPhysicalRay.fun_sum Finset.univ fun k _ =>
    ((((hV k).mul_rate (momentum_gradient hK D k i j)).add
      ((hVD k k).mul (hP i j) Or.inr)).sub
      ((hP k j).mul (hVD i k) Or.inr)).sub
      ((hP i k).mul (hVD j k) Or.inr)).eventuallyEq ?_
  exact .of_forall fun s x => .of_forall fun u => by rfl

private theorem tensor_normal_coefficient (i j k l : Axis) :
    Coeff t (fun s u => normalCoeff (R s) u i j k l) := by
  have hH := metric_value hK D
  have hA := (hH i k).mul (hH l j) False.elim
  have hB := ((hH i j).mul (hH k l) False.elim).scale (-1/2)
  refine (((time_coeff hK D).mul (hA.add hB) False.elim).scale
    (2 * units.gamma / units.kappa)).eventuallyEq (.of_forall fun s x => .of_forall fun u => ?_)
  change _ = (2 * units.gamma / units.kappa) * ((R s).scalarTimeCoeff u x *
    ((R s).metric u x i k * (R s).metric u x l j - (1/2) * ((R s).metric u x i j * (R s).metric u x k l)))
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.add_apply, smul_eq_mul]
  ring

private theorem tensor_normal_coefficient_gradient (a i j k l : Axis) :
    Rate t (fun s u => partialD (normalCoeff (R s) u i j k l) a) := by
  have hH := metric_value hK D
  have hD := metric_gradient hK D a
  have hW := time_coeff hK D
  have hWd := time_coeff_gradient hK D a
  have h₁ := hWd.mul_coefficient (((hH i k).mul (hH l j) False.elim).add
    (((hH i j).mul (hH k l) False.elim).scale (-1/2)))
  have h₂ b c d e := ((hD b c).mul_coefficient (hH d e)).add
    ((hH b c).mul_rate (hD d e))
  refine ((h₁.add (hW.mul_rate ((h₂ i k l j).sub
    ((h₂ i j k l).scale (1/2))))).scale (2 * units.gamma / units.kappa)).eventuallyEq
      (.of_forall fun s x => ?_)
  let r := R s
  filter_upwards [(r.stationary hK).2] with u hu
  rw [normal_coeff_gradient r hu a i j k l x]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, matD_apply, entryD]
  ring

private theorem tensor_normal_gradient (a i j : Axis) :
    Rate t (fun s u =>
      partialD (fun y => units.kappa⁻¹ *
        ((R s).lapse u y * Hamiltonian.speed units.gamma ((R s).metric u y) ((R s).momentum u y) i j)) a) := by
  have hCo := tensor_normal_coefficient hK D i j
  have hCoD := tensor_normal_coefficient_gradient hK D a i j
  have hP := momentum hK D
  have hPD := momentum_gradient hK D a
  have h := ContinuousPhysicalRay.fun_sum Finset.univ fun k _ => ContinuousPhysicalRay.fun_sum Finset.univ fun l _ =>
    ((hCoD k l).mul (hP k l) Or.inr).add ((hCo k l).mul_rate (hPD k l))
  refine h.eventuallyEq (.of_forall fun s x => ?_)
  let r := R s
  filter_upwards [(r.stationary hK).2] with u hu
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
    Rate t (fun s u =>
      partialD (fun y => Hamiltonian.metricLie ((R s).metric u) ((R s).shift u) y i j) a) := by
  have hV k := aux_value hK D (true,some k)
  have hVd b k := aux_gradient hK D (true,some k) b
  have hVdd b k := aux_second hK D (true,some k) a b
  have hM := metric_value hK D
  have hMd := metric_gradient hK D
  have h := ContinuousPhysicalRay.fun_sum Finset.univ fun k _ =>
    ((((((hVd a k).mul (hMd k i j) Or.inr).add
      ((hV k).mul_rate (metric_word hK D [a,k] (by simp) (by simp) i j))).add
      ((hMd a k j).mul (hVd i k) Or.inr)).add
      ((hM k j).mul_rate (hVdd i k))).add
      ((hMd a i k).mul (hVd j k) Or.inr)).add ((hM i k).mul_rate (hVdd j k))
  refine h.eventuallyEq (.of_forall fun s x => ?_)
  let r := R s
  filter_upwards [(r.stationary hK).2, r.metric_smooth_near hK] with u hu hSmooth
  exact (metricLie_gradient r hu (hSmooth 2) a i j x).symm

theorem tensor_metric_gradient (a i j : Axis) :
    Rate t (fun s u => partialD (fun y => units.kappa⁻¹ * ((R s).gen u y).metric i j) a) := by
  refine ((tensor_normal_gradient hK D a i j).add
    ((tensor_shift_gradient hK D a i j).scale units.kappa⁻¹)).eventuallyEq (.of_forall fun s x => ?_)
  filter_upwards [tensor_metric_gradient_split hK (R s) a i j x] with u hu
  exact hu.symm

end QG.Scalar.Geometry.Dirichlet.RateContinuity
