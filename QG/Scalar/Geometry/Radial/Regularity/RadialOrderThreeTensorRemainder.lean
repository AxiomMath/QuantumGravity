import QG.Scalar.Geometry.Radial.Regularity.RadialOrderThreeHessians
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumPrices

/-! Uncommuted remainder of the literal scaled tensor momentum row. -/

noncomputable section
open Filter Matrix MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Scalar.Geometry.Dirichlet.HighScalar (CoefficientRay RateRay BaseRate coefficient_dot_rate rate_matrix_mul_rate rate_matrix_mul_coefficient
    radial_ricci_first_price radial_shell_curvature_price radial_christoffel_rate_price
    radial_gradPair_price radial_kinetic_quadratic_price)

open private flat_connection_second_ray from QG.Scalar.Geometry.Radial.Regularity.RadialHighTensorStress
open private long_gradient_formula momentum_gradient_split Y from QG.Scalar.Geometry.Radial.Evolution.RadialTensorMomentumTransport
open private metric_flatRicci frozen_ricci_second from QG.Scalar.Geometry.Radial.Evolution.RadialTensorRicciRemainder
open private curvatureCoeff curvature_coeff_zero from QG.Scalar.Geometry.Radial.Evolution.RadialTensorStressRemainder
open private rate_div_const rate_square coefficient_div_const from QG.Scalar.Geometry.Radial.Regularity.RadialHighSourceAlgebra
open private gammaJet_eq from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedMomentum
open private scalarOnly_tensor_fields from QG.Canonical.RadialFields

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private theorem long_gradient_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3)
    (k i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s => partialD (longitudinal (Y r s) i j) k) := by
  have hY (a b : Axis) := aux_second_ray (A := A) (C := C) hK hC hm (false,some a) (by simp) k b
  have hL := ((hY j i).add (hY i j)).sub
    ((RateRay.fun_sum Finset.univ (fun l _ => hY l l)).scale (2/3 * kr i j))
  refine hL.eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [long_gradient_formula (Y r s) (fun l => (hs.regular _ (auxiliarySlot_mem _ (false,some l))).1 2)]
  simp only [Y, auxiliarySlot]
  ring

theorem tensor_momentum_transport_remainder (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s x =>
      units.kappa * Hamiltonian.momentumLie (r.momentum s) (r.shift s) x i j -
      ∑ k, (A.a r.t).2.2 k x * partialD (velocity (r.free s) (tt i j)) k x) := by
  have hV (k : Axis) := aux_value_ray (A := A) (C := C) hK hC hm (true,some k)
  have hVd k a := aux_gradient_ray (A := A) (C := C) hK hC hm (true,some a) k
  have hP := momentum_ray (A := A) (C := C) hK hC hm
  have hBase (k : Axis) : BaseRate m (fun (r : SelectedScalarDirection A K C) s =>
      partialD (velocity (r.free s) (tt i j)) k) := by
    refine BaseRate.of_zero fun r => ?_
    simp only [r.free_zero,(scalarOnly_tensor_fields (A.lift r.t).1 i j).2,partialD_zero]
  have hDiff (k : Axis) (r : SelectedScalarDirection A K C) (x : Space3) :=
    (r.free_velocity_word (tt i j) [k] x).differentiableAt
  have hSum := RateRay.fun_sum Finset.univ fun k _ =>
    (((((hV k).sub_base_mul (weight_nonneg m) (hBase k) (hDiff k)).add
      (((hV k).mul_rate (weight_nonneg m) (long_gradient_ray hK hC hm k i j)).scale units.kappa)).add
      (((hVd k k).mul (weight_nonneg m) (hP i j)).scale units.kappa)).sub
      (((hP k j).mul (weight_nonneg m) (hVd k i)).scale units.kappa)).sub
      (((hP i k).mul (weight_nonneg m) (hVd k j)).scale units.kappa)
  refine hSum.eventuallyEq fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  have hκ := (kappa_pos units).ne'
  have hS (k : Axis) : r.shift 0 k x = (A.a r.t).2.2 k x :=
    congrArg (fun a : Aux => a.2.2 k x) (r.stationary hK).1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ k, ((r.shift s k x - r.shift 0 k x) *
      partialD (velocity (r.free s) (tt i j)) k x +
      units.kappa * (r.shift s k x * partialD (longitudinal (Y r s) i j) k x) +
      units.kappa * (partialD (r.shift s k) k x * r.momentum s x i j) -
      units.kappa * (r.momentum s x k j * partialD (r.shift s i) k x) -
      units.kappa * (r.momentum s x i k * partialD (r.shift s j) k x))) = _
  simp only [Hamiltonian.momentumLie, Matrix.of_apply, momentum_gradient_split r hs, hS,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [hκ]
  ring

theorem ricci_remainder (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s x => ricci3 (r.metric s) x i j +
      (r.frozenConformal x)⁻¹ * (units.kappa / 2) * grad2 (position (r.free s) (tt i j)) x) := by
  have hB := metric_inverse_ray (A := A) (C := C) hK hC hm
  have hb := frozen_inverse_ray (A := A) (C := C) hK m
  have hF (k a : Axis) := (flat_connection_second_ray (A := A) (C := C) hK (m := 6) le_rfl k a i j).sub
    (flat_connection_second_ray (A := A) (C := C) hK (m := 6) le_rfl j a i k)
  have hE (k a : Axis) := (hB k a).sub (hb.scale (kr k a))
  have hZ (k a : Axis) (r : SelectedScalarDirection A K C) (x : Space3) :
      (r.metric 0 x)⁻¹ k a - kr k a * (r.frozenConformal x)⁻¹ = 0 := by
    rw [r.inverse_zero hK]
    simp [kr, Matrix.one_apply, mul_comm]
  have hErr := RateRay.fun_sum Finset.univ fun k _ => RateRay.fun_sum Finset.univ fun a _ =>
    (hE k a).zero_mul_frozen (weight_nonneg m) (hZ k a)
      (rate_differentiable (hF k a)) ((restrict_base_rate (by omega) (BaseRate.of_rate (hF k a))))
  have hFirst := radial_ricci_first_price (weight_nonneg m) hB (metric_gradient_ray hK hC hm) i j
  have hU := (aux_second_ray (A := A) hK hC hm (false,none) (by simp) j i).add
    (((scalar_source_rays (A := A) (C := C) hK hC hm).1).scale (kr i j))
  refine ((hErr.add hFirst).sub (hb.mul_rate (weight_nonneg m) (hU.scale (1/2)))).eventuallyEq
    fun r x => ?_
  filter_upwards [r.metric_smooth_near hK, (r.stationary hK).2] with s hm hs
  let F := flatConnectionDerivative (r.metric s) x
  let b := (r.frozenConformal x)⁻¹
  let E (k a : Axis) := F k a i j - F j a i k
  change (∑ k, ∑ a, ((r.metric s x)⁻¹ k a - kr k a * b) * E k a) +
      radialRicciFirst (r.metric s x)⁻¹ (fun k => matD (r.metric s) k x) i j -
      b * (1 / 2 * (partialD (partialD (r.conformal s) i) j x + kr i j * grad2 (r.conformal s) x)) =
    ricci3 (r.metric s) x i j + b * (units.kappa / 2) * grad2 (position (r.free s) (tt i j)) x
  have hFroz : (∑ k, ∑ a, (kr k a * b) * E k a) = b * flatRicci (r.metric s) i j x := by
    calc
      _ = radialRicciSecond (b • (1 : Mat3)) F i j := by
        simp only [radialRicciSecond, Matrix.smul_apply, smul_eq_mul, E, Matrix.one_apply, kr]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
      _ = _ := frozen_ricci_second b (r.metric s) x i j
  rw [radial_ricci_jet_split _ (hm 2) (hs.margins x).1.det_pos.ne' i j]
  simp only [sub_mul, Finset.sum_sub_distrib, hFroz]
  rw [metric_flatRicci r s hs (hm 2) i j x]
  simp only [radialRicciSecond, E, F]
  ring

private theorem raised_rate {ι : Type*} {m : ℕ} {N : ι → ℝ} {B S : MatrixRay ι}
    (hN : ∀ r, 0 ≤ N r)
    (hB : ∀ i j, CoefficientRay m N (fun r s x => B r s x i j))
    (hS : ∀ i j, RateRay m N (fun r s x => S r s x i j)) (i j : Axis) :
    RateRay m N (fun r s x => Hamiltonian.raised (B r s x) (S r s x) i j) := by
  exact RateRay.fun_sum Finset.univ fun k _ => RateRay.fun_sum Finset.univ fun l _ =>
    ((hB i k).mul hN (hB j l)).mul_rate hN (hS k l)

private theorem lapse_covHess_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s x =>
      CurvatureChange.hessian (r.metric s) (r.lapse s) x i j) := by
  have hh := aux_second_ray (A := A) hK hC hm (true,none) (by simp) i j
  have hΓ k := radial_christoffel_rate_price (weight_nonneg m)
    (metric_inverse_ray (A := A) hK hC hm) (metric_gradient_ray hK hC hm) k i j
  refine (hh.sub (RateRay.fun_sum Finset.univ fun k _ =>
    (hΓ k).mul (weight_nonneg m) (lapse_gradient_ray hK hC hm k))).eventuallyEq
    fun r x => Filter.Eventually.of_forall fun s => ?_
  simp only [Pi.sub_apply, CurvatureChange.hessian, Matrix.of_apply, covHess, gammaJet_eq]
  congr 1
  exact congrFun (congrArg (fun f : Function3 => partialD f i) (funext fun y => by
    change _ = partialD (fun x => 1 + auxiliarySlot (r.aux s) (true,none) x) j y
    simp only [partialD, fderiv_const_add])) x

private theorem scalar_curvature_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s x => scalar3 (r.metric s) x) := by
  refine (radial_shell_curvature_price units.gamma (weight_nonneg m)
    (metric_ray (A := A) hK hC hm) (metric_inverse_ray hK hC hm) (momentum_ray hK hC hm)
    (det_inverse_ray hK hC hm) (free_scalar_profile_ray hK m none) (fun k => free_scalar_profile_ray hK m (some k))).eventuallyEq
    fun r x => ?_
  filter_upwards [(r.stationary hK).2] with s hs
  exact (radial_scalar_constraint_normalized units (Energy.data (r.free s))
    (Energy.potentials (r.aux s)) x (hs.margins x).1.det_pos
    (stationary_adm_equations (r.free_smooth s) hs x).1).symm

private theorem stress_pressure_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s x =>
      Hamiltonian.pressure units.gamma (r.metric s x) (r.momentum s x)
        (velocity (r.free s) sc x) (fun k => partialD (position (r.free s) sc) k x) i j) := by
  have hH := metric_ray (A := A) (C := C) hK hC hm
  have hB := metric_inverse_ray (A := A) (C := C) hK hC hm
  have hP := momentum_ray (A := A) (C := C) hK hC hm
  have ha k := free_scalar_profile_ray (A := A) (C := C) hK m (some k)
  have hq := free_scalar_profile_ray (A := A) (C := C) hK m none
  have hV := volume_ray (A := A) (C := C) hK hC hm
  have hVI := volume_inverse_ray (A := A) (C := C) hK hC hm
  have hKinetic := radial_kinetic_quadratic_price (weight_nonneg m) hH hP
  have hMom := rate_matrix_mul_rate (weight_nonneg m) (rate_matrix_mul_coefficient (weight_nonneg m) hP hH) hP
  have hNormal := (((hMom i j).scale 2).sub
    ((coefficient_dot_rate (weight_nonneg m) hH hP).mul (weight_nonneg m) (hP i j))).sub
    ((rate_div_const hKinetic 2).mul_coefficient (weight_nonneg m) (hB i j))
  have hGrad := radial_gradPair_price (weight_nonneg m) hB ha
  have hDyad k l := (ha k).mul (weight_nonneg m) (ha l)
  have hTrace := (rate_div_const (hGrad.sub (rate_square (weight_nonneg m)
    (hq.mul_coefficient (weight_nonneg m) hVI))) 4).mul_coefficient (weight_nonneg m) (hB i j)
  have hRaised := raised_rate (weight_nonneg m) hB hDyad i j
  refine (((hVI.scale units.gamma).mul_rate (weight_nonneg m) hNormal).add
    (hV.mul_rate (weight_nonneg m) (hTrace.sub (hRaised.scale (1/2))))).eventuallyEq
    fun r x => Filter.Eventually.of_forall fun s => ?_
  simp only [Hamiltonian.pressure, Hamiltonian.square, radialKineticQuadratic, Matrix.smul_apply,
    smul_eq_mul, Matrix.sub_apply, Matrix.add_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Hamiltonian.dyad, div_eq_mul_inv]
  rw [show (Matrix.of (fun a b => partialD (position (r.free s) sc) a x *
    partialD (position (r.free s) sc) b x) : Mat3) =
    (fun a b => partialD (position (r.free s) sc) a x *
      partialD (position (r.free s) sc) b x) from rfl]
  rfl

private theorem curvature_coeff_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (i j k l : Axis) :
    CoefficientRay m (weight m (A := A) (K := K) (C := C)) (fun r s => curvatureCoeff r s i j k l) :=
  ((coefficient_div_const (volume_ray (A := A) hK hC hm) units.gamma).scale units.kappa).mul (weight_nonneg m)
    ((lapse_value_ray hK hC hm).mul (weight_nonneg m)
      ((metric_inverse_ray hK hC hm i k).mul (weight_nonneg m) (metric_inverse_ray hK hC hm j l)))

theorem tensor_stress_remainder (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s x =>
      units.kappa * Hamiltonian.stress units (Energy.data (r.free s))
        (Energy.potentials (r.aux s)) (r.lapse s) x i j +
      radialPrincipalWeight A r.t x (tt i j) (some i) *
        grad2 (position (r.free s) (tt i j)) x) := by
  have hB := metric_inverse_ray (A := A) (C := C) hK hC hm
  have hH := lapse_covHess_ray (A := A) (C := C) hK hC hm
  have hV := coefficient_div_const (volume_ray (A := A) (C := C) hK hC hm) units.gamma
  have hN := lapse_value_ray (A := A) (C := C) hK hC hm
  have hS := ((rate_div_const (scalar_curvature_ray (A := A) hK hC hm) 2).mul_coefficient (weight_nonneg m)
    (hB i j)).mul_coefficient (weight_nonneg m) hN
  have hL := ((coefficient_dot_rate (weight_nonneg m) hB hH).mul_coefficient (weight_nonneg m) (hB i j)).sub
    (raised_rate (weight_nonneg m) hB hH i j)
  have hLow := ((hL.sub hS).mul_coefficient (weight_nonneg m) hV).add
    ((stress_pressure_ray (A := A) hK hC hm i j).mul_coefficient (weight_nonneg m) hN)
  have hKhi (k l : Axis) := curvature_coeff_ray (A := A) hK hC hm i j k l
  have hRic := RateRay.fun_sum Finset.univ fun k _ => RateRay.fun_sum Finset.univ fun l _ =>
    (hKhi k l).mul_rate (weight_nonneg m) (ricci_remainder hK hC hm k l)
  have hDiff (k l : Axis) (r : SelectedScalarDirection A K C) (x : Space3) :
      DifferentiableAt ℝ (fun s => grad2 (position (r.free s) (tt k l)) x) 0 := by
    exact DifferentiableAt.fun_sum fun a _ => (r.free_position_word (tt k l) [a,a] x).differentiableAt
  have hBase (k l : Axis) : BaseRate m (fun (r : SelectedScalarDirection A K C) s x =>
      grad2 (position (r.free s) (tt k l)) x) := by
    refine BaseRate.of_zero fun r => ?_
    simp only [r.free_zero, (scalarOnly_tensor_fields (A.lift r.t).1 k l).1, grad2, partialD_zero,
      Pi.zero_apply, Finset.sum_const_zero]
    rfl
  have hCoeff (k l : Axis) := ((hKhi k l).mul (weight_nonneg m)
    ((frozen_inverse_ray hK m).scale (units.kappa / 2)))
  have hDef := RateRay.fun_sum Finset.univ fun k _ => RateRay.fun_sum Finset.univ fun l _ =>
    (hCoeff k l).sub_base_mul (weight_nonneg m) (hBase k l) (hDiff k l)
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
  let F (u : ℝ) (k l : Axis) := curvatureCoeff r u i j k l x
  let Rc (k l : Axis) := ricci3 (r.metric s) x k l
  let S := Hamiltonian.stress units (Energy.data (r.free s))
    (Energy.potentials (r.aux s)) (r.lapse s) x i j
  have hPr :
      (∑ k, ∑ l, F 0 k l * z * D k l) =
      radialPrincipalWeight A r.t x (tt i j) (some i) * D i j := by
    dsimp only [D, F, z]
    simp [curvature_coeff_zero hK r, kr, mul_ite, ite_mul]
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

theorem tensor_momentum_remainder (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s x =>
      units.kappa * (r.gen s x).momentum i j -
      (∑ k, (A.a r.t).2.2 k x * partialD (velocity (r.free s) (tt i j)) k x) -
      radialPrincipalWeight A r.t x (tt i j) (some i) * grad2 (position (r.free s) (tt i j)) x) := by
  refine ((tensor_momentum_transport_remainder (A := A) hK hC hm i j).sub
    (tensor_stress_remainder hK hC hm i j)).eventuallyEq fun r x => Filter.Eventually.of_forall fun s => ?_
  change _ - _ - (_ + _) = units.kappa *
    (Hamiltonian.momentumLie (r.momentum s) (r.shift s) x i j -
      Hamiltonian.stress units (Energy.data (r.free s)) (Energy.potentials (r.aux s))
        (r.lapse s) x i j) - _ - _
  ring

theorem gen_tensor_momentum_priced (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 2 ≤ m ∧ m ≤ 3) (i j : Axis) :
    ∃ B ≥ (0 : ℝ), ∃ d : SelectedScalarDirection A K C → Function3, ∀ r,
      HighScalar.RateJets m (B * weight m r) (d r) ∧ ∀ x,
      HasDerivAt (fun s => units.kappa * (r.gen s x).momentum i j)
        (d r x + (∑ k, (A.a r.t).2.2 k x * partialD (velocity r.w (tt i j)) k x) +
          radialPrincipalWeight A r.t x (tt i j) (some i) * grad2 (position r.w (tt i j)) x) 0 := by
  obtain ⟨B,hB,d,hd⟩ := tensor_momentum_remainder (A := A) hK hC hm i j
  refine ⟨B,hB,d,fun r => ⟨(hd r).2.2.2,fun x => ?_⟩⟩
  have hP := HasDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (r.free_velocity_word (tt i j) [k] x).const_mul ((A.a r.t).2.2 k x)
  have hQ : HasDerivAt (fun s => grad2 (position (r.free s) (tt i j)) x)
      (grad2 (position r.w (tt i j)) x) 0 :=
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ => r.free_position_word (tt i j) [k,k] x
  have h := (((hd r).1 x).add hP).add (hQ.const_mul (radialPrincipalWeight A r.t x (tt i j) (some i)))
  apply h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp only [Pi.add_apply,spatialDerivative,List.foldr_cons,List.foldr_nil]
  change units.kappa * (r.gen s x).momentum i j =
    _ - _ - _ + _ + _
  ring

end QG.Scalar.Geometry.Dirichlet.HighScalar.OrderThree
