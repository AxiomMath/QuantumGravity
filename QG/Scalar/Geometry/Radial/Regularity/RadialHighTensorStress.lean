import QG.Scalar.Geometry.Radial.Regularity.RadialHighTensorMomentumInputs
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorStressRemainder

/-! Compact-date loss-one prices for the actual tensor stress through
arbitrary finite spatial order. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet.HighScalar
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private gammaJet gammaJet_eq from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedMomentum
open private flatConnection_metric_word ricci_eventually from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedScalarSource
open private sliceProfile from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {ι : Type*} {m : ℕ} {N : ι → ℝ}

private theorem coeff_mul_matrix_rate {B P : MatrixRay ι} (hN : ∀ a, 0 ≤ N a)
    (hB : ∀ i j, CoefficientRay m N (fun a s x => B a s x i j))
    (hP : ∀ i j, RateRay m N (fun a s x => P a s x i j)) (i j : Axis) :
    RateRay m N (fun a s x => (B a s x * P a s x) i j) := by
  simp only [Matrix.mul_apply]
  exact RateRay.fun_sum Finset.univ fun k _ => (hB i k).mul_rate hN (hP k j)

private theorem matrix_rate_mul_coeff {B P : MatrixRay ι} (hN : ∀ a, 0 ≤ N a)
    (hP : ∀ i j, RateRay m N (fun a s x => P a s x i j))
    (hB : ∀ i j, CoefficientRay m N (fun a s x => B a s x i j)) (i j : Axis) :
    RateRay m N (fun a s x => (P a s x * B a s x) i j) := by
  simp only [Matrix.mul_apply]
  exact RateRay.fun_sum Finset.univ fun k _ => (hP i k).mul_coefficient hN (hB k j)

private theorem rate_matrix_mul_rate {P Q : MatrixRay ι} (hN : ∀ a, 0 ≤ N a)
    (hP : ∀ i j, RateRay m N (fun a s x => P a s x i j))
    (hQ : ∀ i j, RateRay m N (fun a s x => Q a s x i j)) (i j : Axis) :
    RateRay m N (fun a s x => (P a s x * Q a s x) i j) := by
  simp only [Matrix.mul_apply]
  exact RateRay.fun_sum Finset.univ (fun k _ => (hP i k).mul hN (hQ k j))

private theorem coefficient_dot_rate {B P : MatrixRay ι} (hN : ∀ a, 0 ≤ N a)
    (hB : ∀ i j, CoefficientRay m N (fun a s x => B a s x i j))
    (hP : ∀ i j, RateRay m N (fun a s x => P a s x i j)) :
    RateRay m N (fun a s x => dot3 (B a s x) (P a s x)) := by
  exact RateRay.fun_sum Finset.univ (fun i _ =>
    RateRay.fun_sum Finset.univ (fun j _ => (hB i j).mul_rate hN (hP i j)))

private theorem rate_dot_rate {P Q : MatrixRay ι} (hN : ∀ a, 0 ≤ N a)
    (hP : ∀ i j, RateRay m N (fun a s x => P a s x i j))
    (hQ : ∀ i j, RateRay m N (fun a s x => Q a s x i j)) :
    RateRay m N (fun a s x => dot3 (P a s x) (Q a s x)) := by
  exact RateRay.fun_sum Finset.univ (fun i _ =>
    RateRay.fun_sum Finset.univ (fun j _ => (hP i j).mul hN (hQ i j)))

private theorem rate_square {f : ScalarRay ι} (hN : ∀ a, 0 ≤ N a) (hf : RateRay m N f) :
    RateRay m N (fun a s x => f a s x ^ 2) := by
  simpa only [pow_two] using hf.mul hN hf

private theorem rate_div_const {f : ScalarRay ι} (hf : RateRay m N f) (r : ℝ) :
    RateRay m N (fun a s x => f a s x / r) := by
  have he : (fun a s x => f a s x / r) = r⁻¹ • f := by
    funext a s x
    change f a s x / r = r⁻¹ * f a s x
    rw [div_eq_mul_inv, mul_comm]
  rw [he]
  exact hf.scale r⁻¹

private theorem coefficient_div_const {f : ScalarRay ι} (hf : CoefficientRay m N f) (r : ℝ) :
    CoefficientRay m N (fun a s x => f a s x / r) := by
  have he : (fun a s x => f a s x / r) = r⁻¹ • f := by
    funext a s x
    change f a s x / r = r⁻¹ * f a s x
    rw [div_eq_mul_inv, mul_comm]
  rw [he]
  exact hf.scale r⁻¹

private theorem radial_flat_connection_price {D : MetricJetRay ι}
    (hD : ∀ k i j, RateRay m N (fun a s x => D a s x k i j))
    (a i j : Axis) :
    RateRay m N (fun t s x =>
      (D t s x i a j + D t s x j a i - D t s x a i j) / 2) :=
  rate_div_const (((hD i a j).add (hD j a i)).sub (hD a i j)) 2

private theorem radial_christoffel_rate_price {B : MatrixRay ι} {D : MetricJetRay ι}
    (hN : ∀ a, 0 ≤ N a)
    (hB : ∀ i j, CoefficientRay m N (fun a s x => B a s x i j))
    (hD : ∀ k i j, RateRay m N (fun a s x => D a s x k i j)) (a i j : Axis) :
    RateRay m N (fun t s x => gammaJet (B t s x) (D t s x) a i j) :=
  RateRay.fun_sum Finset.univ fun b _ =>
    (hB a b).mul_rate hN (radial_flat_connection_price hD b i j)

private theorem radial_christoffel_product_price {B : MatrixRay ι} {D : MetricJetRay ι}
    (hN : ∀ a, 0 ≤ N a)
    (hB : ∀ i j, RateRay m N (fun a s x => B a s x i j))
    (hD : ∀ k i j, RateRay m N (fun a s x => D a s x k i j)) (a i j : Axis) :
    RateRay m N (fun t s x => gammaJet (B t s x) (D t s x) a i j) :=
  RateRay.fun_sum Finset.univ fun b _ =>
    (hB a b).mul hN (radial_flat_connection_price hD b i j)

private theorem radial_ricci_first_price {B : MatrixRay ι} {D : MetricJetRay ι}
    (hN : ∀ a, 0 ≤ N a)
    (hB : ∀ i j, CoefficientRay m N (fun a s x => B a s x i j))
    (hD : ∀ k i j, RateRay m N (fun a s x => D a s x k i j)) (i j : Axis) :
    RateRay m N (fun t s x => radialRicciFirst (B t s x) (D t s x) i j) := by
  have h1 (k a b : Axis) : RateRay m N (fun t s x => (-(B t s x * D t s x k * B t s x)) a b) := by
    simp only [Matrix.neg_apply]
    change RateRay m N (-(fun t s x => (B t s x * D t s x k * B t s x) a b))
    simpa only [neg_one_smul] using
      (matrix_rate_mul_coeff hN (coeff_mul_matrix_rate hN hB (hD k)) hB a b).scale (-1)
  exact RateRay.fun_sum Finset.univ fun k _ =>
    ((radial_christoffel_product_price hN (h1 k) hD k i j).sub
      (radial_christoffel_product_price hN (h1 j) hD k i k)).add
      (RateRay.fun_sum Finset.univ fun l _ =>
        ((radial_christoffel_rate_price hN hB hD k k l).mul hN
          (radial_christoffel_rate_price hN hB hD l i j)).sub
        ((radial_christoffel_rate_price hN hB hD k j l).mul hN
          (radial_christoffel_rate_price hN hB hD l i k)))

private theorem radial_kinetic_quadratic_price {H P : MatrixRay ι} (hN : ∀ a, 0 ≤ N a)
    (hH : ∀ i j, CoefficientRay m N (fun a s x => H a s x i j))
    (hP : ∀ i j, RateRay m N (fun a s x => P a s x i j)) :
    RateRay m N (fun a s x => radialKineticQuadratic (H a s x) (P a s x)) :=
  (rate_dot_rate hN hP (matrix_rate_mul_coeff hN
    (coeff_mul_matrix_rate hN hH hP) hH)).sub
      (rate_div_const (rate_square hN (coefficient_dot_rate hN hH hP)) 2)

private theorem radial_gradPair_price {B : MatrixRay ι} {a : Axis → ScalarRay ι}
    (hN : ∀ t, 0 ≤ N t)
    (hB : ∀ i j, CoefficientRay m N (fun t s x => B t s x i j))
    (ha : ∀ i, RateRay m N (a i)) :
    RateRay m N (fun t s x => gradPair (B t s x) (fun i => a i t s x)) :=
  RateRay.fun_sum Finset.univ fun i _ => RateRay.fun_sum Finset.univ fun j _ =>
    ((hB i j).mul_rate hN (ha i)).mul hN (ha j)

private theorem raised_rate {ι : Type*} {N : ι → ℝ} {B S : MatrixRay ι}
    (hN : ∀ r, 0 ≤ N r)
    (hB : ∀ i j, CoefficientRay m N (fun r s x => B r s x i j))
    (hS : ∀ i j, RateRay m N (fun r s x => S r s x i j)) (i j : Axis) :
    RateRay m N (fun r s x => Hamiltonian.raised (B r s x) (S r s x) i j) := by
  exact RateRay.fun_sum Finset.univ fun k _ => RateRay.fun_sum Finset.univ fun l _ =>
    ((hB i k).mul hN (hB j l)).mul_rate hN (hS k l)


variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private theorem flat_connection_second_ray (hK : IsCompact K) {m : ℕ} (hm : 6 ≤ m)
    (k a i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s x => flatConnectionDerivative (r.metric s) x k a i j) := by
  have h₁ := metric_second_ray (A := A) (C := C) hK hm k i a j
  have h₂ := metric_second_ray (A := A) (C := C) hK hm k j a i
  have h₃ := metric_second_ray (A := A) (C := C) hK hm k a i j
  refine (rate_div_const ((h₁.add h₂).sub h₃) 2).eventuallyEq fun r x => ?_
  filter_upwards [r.metric_smooth_near hK] with s hs
  rw [flatConnection_metric_word r s (hs 2) x k a i j]
  exact div_eq_mul_inv _ _

private theorem ricci_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m)
    (i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s x => ricci3 (r.metric s) x i j) := by
  have hN := weight_nonneg (A := A) (K := K) (C := C) m
  have hB := metric_inverse_ray (A := A) (C := C) hK hC hm
  have hD := metric_gradient_ray (A := A) (C := C) hK hC hm
  have hF := flat_connection_second_ray (A := A) (C := C) hK hm
  have hS : RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s x => radialRicciSecond (r.metric s x)⁻¹ (flatConnectionDerivative (r.metric s) x) i j) :=
    RateRay.fun_sum Finset.univ fun k _ => RateRay.fun_sum Finset.univ fun a _ =>
      (hB k a).mul_rate hN ((hF k a i j).sub (hF j a i k))
  exact (hS.add (radial_ricci_first_price hN hB hD i j)).eventuallyEq
    fun r x => (ricci_eventually hK r x i j).symm

private theorem lapse_covHess_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m)
    (i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s x => CurvatureChange.hessian (r.metric s) (r.lapse s) x i j) := by
  have hN := weight_nonneg (A := A) (K := K) (C := C) m
  have hh := aux_second_ray (A := A) (C := C) hK hm (true,none) i j
  have hΓ k := radial_christoffel_rate_price hN
    (metric_inverse_ray (A := A) (C := C) hK hC hm)
    (metric_gradient_ray (A := A) (C := C) hK hC hm) k i j
  refine (hh.sub (RateRay.fun_sum Finset.univ fun k _ =>
    (hΓ k).mul hN (lapse_gradient_ray hK hC hm k))).eventuallyEq
    fun r x => Filter.Eventually.of_forall fun s => ?_
  simp only [Pi.sub_apply, CurvatureChange.hessian, Matrix.of_apply, covHess, gammaJet_eq]
  congr 1
  exact congrFun (congrArg (fun f : Function3 => partialD f i) (funext fun y => by
    change _ = partialD (fun x => 1 + auxiliarySlot (r.aux s) (true,none) x) j y
    simp only [partialD, fderiv_const_add])) x

private theorem stress_pressure_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m) (i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C)) (fun r s x =>
      Hamiltonian.pressure units.gamma (r.metric s x) (r.momentum s x)
        (velocity (r.free s) sc x) (fun k => partialD (position (r.free s) sc) k x) i j) := by
  have hH := metric_ray (A := A) (C := C) hK hC hm
  have hB := metric_inverse_ray (A := A) (C := C) hK hC hm
  have hP := momentum_ray (A := A) (C := C) hK hC hm
  have ha := fun k : Axis => free_scalar_profile_ray (A := A) (C := C) hK m (some k) [] (by simp)
  have hq := free_scalar_profile_ray (A := A) (C := C) hK m none [] (by simp)
  have hV := volume_ray (A := A) (C := C) hK hC hm
  have hVI := volume_inverse_ray (A := A) (C := C) hK hC hm
  have hKinetic := radial_kinetic_quadratic_price (weight_nonneg m) hH hP
  have hMom := rate_matrix_mul_rate (weight_nonneg m) (matrix_rate_mul_coeff (weight_nonneg m) hP hH) hP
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


theorem tensor_stress_ray (hK : IsCompact K) (hC : 0 ≤ C) {m : ℕ} (hm : 6 ≤ m)
    (i j : Axis) :
    RateRay m (weight m (A := A) (K := K) (C := C))
      (fun r s x => Hamiltonian.stress units (Energy.data (r.free s))
        (Energy.potentials (r.aux s)) (r.lapse s) x i j) := by
  have hN := weight_nonneg (A := A) (K := K) (C := C) m
  have hB := metric_inverse_ray (A := A) (C := C) hK hC hm
  have hH := lapse_covHess_ray (A := A) (C := C) hK hC hm
  let R : MatrixRay (SelectedScalarDirection A K C) := fun r s x => Matrix.of (ricci3 (r.metric s) x)
  have hR (k l : Axis) : RateRay m (weight m) (fun r s x => R r s x k l) :=
    ricci_ray hK hC hm k l
  have hVolume := coefficient_div_const (volume_ray (A := A) (C := C) hK hC hm) units.gamma
  have hLapse := lapse_value_ray (A := A) (C := C) hK hC hm
  have hScalar := (rate_div_const (coefficient_dot_rate hN hB hR) 2).mul_coefficient hN (hB i j)
  have hCurvature := (raised_rate hN hB hR i j).sub hScalar
  have hHess := ((coefficient_dot_rate hN hB hH).mul_coefficient hN (hB i j)).sub
    (raised_rate hN hB hH i j)
  have hPressure := stress_pressure_ray (A := A) (C := C) hK hC hm i j
  exact (hVolume.mul_rate hN ((hLapse.mul_rate hN hCurvature).add hHess)).add
    (hLapse.mul_rate hN hPressure)

end QG.Scalar.Geometry.Dirichlet.HighScalar
