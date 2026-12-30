import QG.Scalar.Geometry.Radial.Evolution.RadialTensorRicciRemainder
import QG.Scalar.Geometry.Radial.Evolution.RadialScalarGeneratorPrices

/-! The physical ADM tensor stress has one unpriced principal term.
The actual conformal and lapse Hessian prices control the rest. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open private gammaJet_eq from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedMomentum
open private rate_div_const rate_square coefficient_div_const from QG.Scalar.Geometry.Radial.Evolution.RadialScalarPolynomialPrice
open private scalarOnly_tensor_fields from QG.Canonical.RadialFields

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

private theorem raised_rate {ι : Type*} {N : ι → ℝ} {B S : MatrixRay ι}
    (hN : ∀ r, 0 ≤ N r)
    (hB : ∀ i j, CoefficientRay N (fun r s x => B r s x i j))
    (hS : ∀ i j, RateRay N (fun r s x => S r s x i j)) (i j : Axis) :
    RateRay N (fun r s x => Hamiltonian.raised (B r s x) (S r s x) i j) := by
  exact RateRay.fun_sum Finset.univ fun k _ => RateRay.fun_sum Finset.univ fun l _ =>
    ((hB i k).mul hN (hB j l)).mul_rate hN (hS k l)

namespace SelectedScalarDirection

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private theorem lapse_covHess_ray (hK : IsCompact K) (hC : 0 ≤ C) (i j : Axis) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s x =>
      CurvatureChange.hessian (r.metric s) (r.lapse s) x i j) := by
  have hh := scalar_hessian_ray (A := A) hK hC true i j
  have hΓ k := radial_christoffel_rate_price weight_nonneg
    (metric_inverse_ray (A := A) hK hC) (metric_gradient_ray hK hC) k i j
  refine (hh.sub (RateRay.fun_sum Finset.univ fun k _ =>
    (hΓ k).mul weight_nonneg (lapse_gradient_ray hK hC k))).eventuallyEq
    fun r x => Filter.Eventually.of_forall fun s => ?_
  simp only [Pi.sub_apply, CurvatureChange.hessian, Matrix.of_apply, covHess, gammaJet_eq]
  congr 1
  exact congrFun (congrArg (fun f : Function3 => partialD f i) (funext fun y => by
    change _ = partialD (fun x => 1 + auxiliarySlot (r.aux s) (true,none) x) j y
    simp only [partialD, fderiv_const_add])) x

private theorem scalar_curvature_ray (hK : IsCompact K) (hC : 0 ≤ C) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s x => scalar3 (r.metric s) x) := by
  refine (radial_shell_curvature_price units.gamma weight_nonneg
    (metric_ray (A := A) hK hC) (metric_inverse_ray hK hC) (momentum_ray hK hC)
    (det_inverse_ray hK hC) (free_velocity_ray hK sc) (free_gradient_ray hK sc)).eventuallyEq
    fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  exact (radial_scalar_constraint_normalized units (Energy.data (r.free s))
    (Energy.potentials (r.aux s)) x (hs.margins x).1.det_pos
    (stationary_adm_equations (r.free_smooth s) hs x).1).symm

private theorem stress_pressure_ray (hK : IsCompact K) (hC : 0 ≤ C) (i j : Axis) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s x =>
      Hamiltonian.pressure units.gamma (r.metric s x) (r.momentum s x)
        (velocity (r.free s) sc x) (fun k => partialD (position (r.free s) sc) k x) i j) := by
  have hH := metric_ray (A := A) (C := C) hK hC
  have hB := metric_inverse_ray (A := A) (C := C) hK hC
  have hP := momentum_ray (A := A) (C := C) hK hC
  have ha := free_gradient_ray (A := A) (C := C) hK sc
  have hq := free_velocity_ray (A := A) (C := C) hK sc
  have hV := volume_ray (A := A) (C := C) hK hC
  have hVI := volume_inverse_ray (A := A) (C := C) hK hC
  have hKinetic := radial_kinetic_quadratic_price weight_nonneg hH hP
  have hMom := rate_matrix_mul_rate weight_nonneg (rate_matrix_mul_coefficient weight_nonneg hP hH) hP
  have hNormal := (((hMom i j).scale 2).sub
    ((coefficient_dot_rate weight_nonneg hH hP).mul weight_nonneg (hP i j))).sub
    ((rate_div_const hKinetic 2).mul_coefficient weight_nonneg (hB i j))
  have hGrad := radial_gradPair_price weight_nonneg hB ha
  have hDyad k l := (ha k).mul weight_nonneg (ha l)
  have hTrace := (rate_div_const (hGrad.sub (rate_square weight_nonneg
    (hq.mul_coefficient weight_nonneg hVI))) 4).mul_coefficient weight_nonneg (hB i j)
  have hRaised := raised_rate weight_nonneg hB hDyad i j
  refine (((hVI.scale units.gamma).mul_rate weight_nonneg hNormal).add
    (hV.mul_rate weight_nonneg (hTrace.sub (hRaised.scale (1/2))))).eventuallyEq
    fun r x => Filter.Eventually.of_forall fun s => ?_
  simp only [Hamiltonian.pressure, Hamiltonian.square, radialKineticQuadratic, Matrix.smul_apply,
    smul_eq_mul, Matrix.sub_apply, Matrix.add_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Hamiltonian.dyad, div_eq_mul_inv]
  rw [show (Matrix.of (fun a b => partialD (position (r.free s) sc) a x *
    partialD (position (r.free s) sc) b x) : Mat3) =
    (fun a b => partialD (position (r.free s) sc) a x *
      partialD (position (r.free s) sc) b x) from rfl]

private abbrev curvatureCoeff (r : SelectedScalarDirection A K C) (s : ℝ)
    (i j k l : Axis) (x : Space3) : ℝ :=
  (units.kappa * (Real.sqrt (r.metric s x).det / units.gamma)) *
    (r.lapse s x * ((r.metric s x)⁻¹ i k * (r.metric s x)⁻¹ j l))

private theorem curvature_coeff_ray (hK : IsCompact K) (hC : 0 ≤ C) (i j k l : Axis) :
    CoefficientRay (weight (A := A) (K := K) (C := C)) (fun r s => r.curvatureCoeff s i j k l) :=
  ((coefficient_div_const (volume_ray (A := A) hK hC) units.gamma).scale units.kappa).mul weight_nonneg
    ((lapse_value_ray hK hC).mul weight_nonneg
      ((metric_inverse_ray hK hC i k).mul weight_nonneg (metric_inverse_ray hK hC j l)))

private theorem curvature_coeff_zero (hK : IsCompact K) (r : SelectedScalarDirection A K C)
    (i j k l : Axis) (x : Space3) :
    r.curvatureCoeff 0 i j k l x * ((r.frozenConformal x)⁻¹ * (units.kappa / 2)) =
      radialPrincipalWeight A r.t x (tt i j) (some i) * (kr i k * kr j l) := by
  unfold curvatureCoeff
  rw [r.volume_zero hK, r.inverse_zero hK, r.frozenConformal_eq]
  change _ = ((1 + (A.a r.t).2.1 x) * (conf (A.D r.t) ‖x‖ ^ 6)⁻¹) * (kr i k * kr j l)
  have hN : r.lapse 0 x = 1 + (A.a r.t).2.1 x :=
    congrArg (fun u : Aux => 1 + u.2.1 x) (r.stationary hK).1
  rw [hN]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, kr]
  have hψ : conf (A.D r.t) ‖x‖ ≠ 0 :=
    (zero_lt_one.trans_le (regularSolve_conformal_ge_one
      (regularSolve_toAmp_of_represents (A.lift r.t)) x)).ne'
  field_simp [hψ, (gamma_pos units).ne']
  linear_combination (1 + (A.a r.t).2.1 x) *
     (if i = k then 1 else 0) * (if j = l then 1 else 0) * kappa_sq units

theorem tensor_stress_remainder (hK : IsCompact K) (hC : 0 ≤ C) (i j : Axis) :
    RateRay (weight (A := A) (K := K) (C := C)) (fun r s x =>
      units.kappa * Hamiltonian.stress units (Energy.data (r.free s))
        (Energy.potentials (r.aux s)) (r.lapse s) x i j +
      radialPrincipalWeight A r.t x (tt i j) (some i) *
        grad2 (position (r.free s) (tt i j)) x) := by
  have hB := metric_inverse_ray (A := A) (C := C) hK hC
  have hH := lapse_covHess_ray (A := A) (C := C) hK hC
  have hV := coefficient_div_const (volume_ray (A := A) (C := C) hK hC) units.gamma
  have hN := lapse_value_ray (A := A) (C := C) hK hC
  have hS := ((rate_div_const (scalar_curvature_ray (A := A) hK hC) 2).mul_coefficient weight_nonneg
    (hB i j)).mul_coefficient weight_nonneg hN
  have hL := ((coefficient_dot_rate weight_nonneg hB hH).mul_coefficient weight_nonneg (hB i j)).sub
    (raised_rate weight_nonneg hB hH i j)
  have hLow := ((hL.sub hS).mul_coefficient weight_nonneg hV).add
    ((stress_pressure_ray (A := A) hK hC i j).mul_coefficient weight_nonneg hN)
  have hKhi (k l : Axis) := curvature_coeff_ray (A := A) hK hC i j k l
  have hRic := RateRay.fun_sum Finset.univ fun k _ => RateRay.fun_sum Finset.univ fun l _ =>
    (hKhi k l).mul_rate weight_nonneg (ricci_remainder hK hC k l)
  have hDiff (k l : Axis) (r : SelectedScalarDirection A K C) (x : Space3) :
      DifferentiableAt ℝ (fun s => grad2 (position (r.free s) (tt k l)) x) 0 := by
    exact DifferentiableAt.fun_sum fun a _ => (r.free_position_word (tt k l) [a,a] x).differentiableAt
  have hBase (k l : Axis) : BaseRate (fun (r : SelectedScalarDirection A K C) s x =>
      grad2 (position (r.free s) (tt k l)) x) := by
    refine (RateRay.zero (N := weight)).base.atZero fun r => ?_
    simp only [free_zero, (scalarOnly_tensor_fields (A.lift r.t).1 k l).1, grad2, partialD_zero,
      Pi.zero_apply, Finset.sum_const_zero]
    rfl
  have hCoeff (k l : Axis) := ((hKhi k l).mul weight_nonneg
    ((frozen_inverse_price hK).scale (units.kappa / 2)))
  have hDef := RateRay.fun_sum Finset.univ fun k _ => RateRay.fun_sum Finset.univ fun l _ =>
    (hCoeff k l).sub_base_mul weight_nonneg (hBase k l) (hDiff k l)
  refine (((hLow.scale units.kappa).add hRic).sub hDef).eventuallyEq
    fun r x => Filter.Eventually.of_forall fun s => ?_
  let V := Real.sqrt (r.metric s x).det / units.gamma
  let B := (r.metric s x)⁻¹
  let H := CurvatureChange.hessian (r.metric s) (r.lapse s) x
  let N := r.lapse s x
  let R := scalar3 (r.metric s) x
  let P := Hamiltonian.pressure units.gamma (r.metric s x) (r.momentum s x)
    (velocity (r.free s) sc x) (fun k => partialD (position (r.free s) sc) k x) i j
  let L := units.kappa * ((dot3 B H * B i j - Hamiltonian.raised B H i j -
    R / 2 * B i j * N) * V + P * N)
  let z := (r.frozenConformal x)⁻¹ * (units.kappa / 2)
  let D (k l : Axis) := grad2 (position (r.free s) (tt k l)) x
  let F (u : ℝ) (k l : Axis) := r.curvatureCoeff u i j k l x
  let Rc (k l : Axis) := ricci3 (r.metric s) x k l
  let S := Hamiltonian.stress units (Energy.data (r.free s))
    (Energy.potentials (r.aux s)) (r.lapse s) x i j
  have hPr :
      (∑ k, ∑ l, F 0 k l * z * D k l) =
      radialPrincipalWeight A r.t x (tt i j) (some i) * D i j := by
    dsimp only [D, F, z]
    simp [r.curvature_coeff_zero hK, kr, mul_ite, ite_mul]
  have hRaise :
      units.kappa * (V * (N * Hamiltonian.raised B (Matrix.of Rc) i j)) =
      ∑ k, ∑ l, F s k l * Rc k l := by
    simp only [Hamiltonian.raised, Matrix.of_apply, Finset.mul_sum, F, curvatureCoeff, V, N, B]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hS : units.kappa * S =
      L + units.kappa * (V * (N * Hamiltonian.raised B (Matrix.of Rc) i j)) := by
    change units.kappa * (V * (N * (Hamiltonian.raised B (Matrix.of Rc) i j -
      R / 2 * B i j) + (dot3 B H * B i j - Hamiltonian.raised B H i j)) + N * P) = _
    dsimp only [L]
    ring
  change L + (∑ k, ∑ l, F s k l * (Rc k l + z * D k l)) -
      (∑ k, ∑ l, (F s k l * ((units.kappa / 2) * (r.frozenConformal x)⁻¹) -
        F 0 k l * ((units.kappa / 2) * (r.frozenConformal x)⁻¹)) * D k l) =
    units.kappa * S + radialPrincipalWeight A r.t x (tt i j) (some i) * D i j
  rw [← hPr, hS, hRaise]
  have hz : (units.kappa / 2) * (r.frozenConformal x)⁻¹ = z := mul_comm _ _
  simp_rw [hz, mul_add, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [mul_assoc]
  ring

end SelectedScalarDirection

end QG.Scalar.Geometry.Dirichlet
