import QG.Scalar.Geometry.Radial.Regularity.RadialRateZeroGenerator
import QG.Scalar.Geometry.Radial.Regularity.RadialHighTensorStress

/-! Strong physical L² continuity of the actual differentiated tensor stress. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet.RateContinuity
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private gammaJet gammaJet_eq from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedMomentum
open private flatConnection_metric_word ricci_eventually from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedScalarSource
open private sliceProfile from QG.Scalar.Geometry.Radial.Evolution.RadialFourierEuler

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {t : ℝ}

private theorem coeff_mul_matrix_rate {B P : MatrixRay ℝ} (hB : ∀ i j, Coeff t (fun a s x => B a s x i j))
    (hP : ∀ i j, Rate t (fun a s x => P a s x i j)) (i j : Axis) :
    Rate t (fun a s x => (B a s x * P a s x) i j) := by
  simp only [Matrix.mul_apply]
  exact ContinuousPhysicalRay.fun_sum Finset.univ fun k _ => (hB i k).mul_rate (hP k j)

private theorem matrix_rate_mul_coeff {B P : MatrixRay ℝ} (hP : ∀ i j, Rate t (fun a s x => P a s x i j))
    (hB : ∀ i j, Coeff t (fun a s x => B a s x i j)) (i j : Axis) :
    Rate t (fun a s x => (P a s x * B a s x) i j) := by
  simp only [Matrix.mul_apply]
  exact ContinuousPhysicalRay.fun_sum Finset.univ fun k _ => (hP i k).mul_coefficient (hB k j)

private theorem rate_matrix_mul_rate {P Q : MatrixRay ℝ} (hP : ∀ i j, Rate t (fun a s x => P a s x i j))
    (hQ : ∀ i j, Rate t (fun a s x => Q a s x i j)) (i j : Axis) :
    Rate t (fun a s x => (P a s x * Q a s x) i j) := by
  simp only [Matrix.mul_apply]
  exact ContinuousPhysicalRay.fun_sum Finset.univ (fun k _ => (hP i k).mul (hQ k j) Or.inr)

private theorem coefficient_dot_rate {B P : MatrixRay ℝ} (hB : ∀ i j, Coeff t (fun a s x => B a s x i j))
    (hP : ∀ i j, Rate t (fun a s x => P a s x i j)) :
    Rate t (fun a s x => dot3 (B a s x) (P a s x)) := by
  exact ContinuousPhysicalRay.fun_sum Finset.univ (fun i _ =>
    ContinuousPhysicalRay.fun_sum Finset.univ (fun j _ => (hB i j).mul_rate (hP i j)))

private theorem rate_dot_rate {P Q : MatrixRay ℝ} (hP : ∀ i j, Rate t (fun a s x => P a s x i j))
    (hQ : ∀ i j, Rate t (fun a s x => Q a s x i j)) :
    Rate t (fun a s x => dot3 (P a s x) (Q a s x)) := by
  exact ContinuousPhysicalRay.fun_sum Finset.univ (fun i _ =>
    ContinuousPhysicalRay.fun_sum Finset.univ (fun j _ => (hP i j).mul (hQ i j) Or.inr))

private theorem rate_square {f : ScalarRay ℝ} (hf : Rate t f) :
    Rate t (fun a s x => f a s x ^ 2) := by
  simp only [pow_two]
  change Rate t (f * f)
  exact hf.mul hf Or.inr

private theorem rate_div_const {f : ScalarRay ℝ} (hf : Rate t f) (r : ℝ) :
    Rate t (fun a s x => f a s x / r) := by
  have he : (fun a s x => f a s x / r) = r⁻¹ • f := by
    funext a s x
    change f a s x / r = r⁻¹ * f a s x
    rw [div_eq_mul_inv, mul_comm]
  rw [he]
  exact hf.scale r⁻¹

private theorem coefficient_div_const {f : ScalarRay ℝ} (hf : Coeff t f) (r : ℝ) :
    Coeff t (fun a s x => f a s x / r) := by
  have he : (fun a s x => f a s x / r) = r⁻¹ • f := by
    funext a s x
    change f a s x / r = r⁻¹ * f a s x
    rw [div_eq_mul_inv, mul_comm]
  rw [he]
  exact hf.scale r⁻¹

private theorem radial_flat_connection_price {D : MetricJetRay ℝ}
    (hD : ∀ k i j, Rate t (fun a s x => D a s x k i j))
    (a i j : Axis) :
    Rate t (fun t s x =>
      (D t s x i a j + D t s x j a i - D t s x a i j) / 2) :=
  rate_div_const (((hD i a j).add (hD j a i)).sub (hD a i j)) 2

private theorem radial_christoffel_rate_price {B : MatrixRay ℝ} {D : MetricJetRay ℝ}
    (hB : ∀ i j, Coeff t (fun a s x => B a s x i j))
    (hD : ∀ k i j, Rate t (fun a s x => D a s x k i j)) (a i j : Axis) :
    Rate t (fun t s x => gammaJet (B t s x) (D t s x) a i j) :=
  ContinuousPhysicalRay.fun_sum Finset.univ fun b _ =>
    (hB a b).mul_rate (radial_flat_connection_price hD b i j)

private theorem radial_christoffel_product_price {B : MatrixRay ℝ} {D : MetricJetRay ℝ}
    (hB : ∀ i j, Rate t (fun a s x => B a s x i j))
    (hD : ∀ k i j, Rate t (fun a s x => D a s x k i j)) (a i j : Axis) :
    Rate t (fun t s x => gammaJet (B t s x) (D t s x) a i j) :=
  ContinuousPhysicalRay.fun_sum Finset.univ fun b _ =>
    (hB a b).mul (radial_flat_connection_price hD b i j) Or.inr

private theorem radial_ricci_first_price {B : MatrixRay ℝ} {D : MetricJetRay ℝ}
    (hB : ∀ i j, Coeff t (fun a s x => B a s x i j))
    (hD : ∀ k i j, Rate t (fun a s x => D a s x k i j)) (i j : Axis) :
    Rate t (fun t s x => radialRicciFirst (B t s x) (D t s x) i j) := by
  have h1 (k a b : Axis) : Rate t (fun t s x => (-(B t s x * D t s x k * B t s x)) a b) := by
    simp only [Matrix.neg_apply]
    change Rate t (-(fun t s x => (B t s x * D t s x k * B t s x) a b))
    simpa only [neg_one_smul] using
      (matrix_rate_mul_coeff (coeff_mul_matrix_rate hB (hD k)) hB a b).scale (-1)
  exact ContinuousPhysicalRay.fun_sum Finset.univ fun k _ =>
    ((radial_christoffel_product_price (h1 k) hD k i j).sub
      (radial_christoffel_product_price (h1 j) hD k i k)).add
      (ContinuousPhysicalRay.fun_sum Finset.univ fun l _ =>
        ((radial_christoffel_rate_price hB hD k k l).mul
          (radial_christoffel_rate_price hB hD l i j) Or.inr).sub
        ((radial_christoffel_rate_price hB hD k j l).mul
          (radial_christoffel_rate_price hB hD l i k) Or.inr))

private theorem radial_kinetic_quadratic_price {H P : MatrixRay ℝ} (hH : ∀ i j, Coeff t (fun a s x => H a s x i j))
    (hP : ∀ i j, Rate t (fun a s x => P a s x i j)) :
    Rate t (fun a s x => radialKineticQuadratic (H a s x) (P a s x)) :=
  (rate_dot_rate hP (matrix_rate_mul_coeff
    (coeff_mul_matrix_rate hH hP) hH)).sub
      (rate_div_const (rate_square (coefficient_dot_rate hH hP)) 2)

private theorem radial_gradPair_price {B : MatrixRay ℝ} {a : Axis → ScalarRay ℝ}
    (hB : ∀ i j, Coeff t (fun t s x => B t s x i j))
    (ha : ∀ i, Rate t (a i)) :
    Rate t (fun t s x => gradPair (B t s x) (fun i => a i t s x)) :=
  ContinuousPhysicalRay.fun_sum Finset.univ fun i _ => ContinuousPhysicalRay.fun_sum Finset.univ fun j _ =>
    ((hB i j).mul_rate (ha i)).mul (ha j) Or.inr

private theorem raised_rate {B S : MatrixRay ℝ}
    (hB : ∀ i j, Coeff t (fun r s x => B r s x i j))
    (hS : ∀ i j, Rate t (fun r s x => S r s x i j)) (i j : Axis) :
    Rate t (fun r s x => Hamiltonian.raised (B r s x) (S r s x) i j) := by
  exact ContinuousPhysicalRay.fun_sum Finset.univ fun k _ => ContinuousPhysicalRay.fun_sum Finset.univ fun l _ =>
    ((hB i k).mul (hB j l) False.elim).mul_rate (hS k l)


variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ} {w : Amp}
  (hK : IsCompact K) (D : LocalDirections A K C t w)

local notation "R" => D.direction

include hK

private theorem flat_connection_second (k a i j : Axis) :
    Rate t (fun s u x => flatConnectionDerivative ((R s).metric u) x k a i j) := by
  have h₁ := metric_word hK D [k,i] (by simp) (by simp) a j
  have h₂ := metric_word hK D [k,j] (by simp) (by simp) a i
  have h₃ := metric_word hK D [k,a] (by simp) (by simp) i j
  refine (rate_div_const ((h₁.add h₂).sub h₃) 2).eventuallyEq (.of_forall fun s x => ?_)
  let r := R s
  filter_upwards [r.metric_smooth_near hK] with u hu
  rw [flatConnection_metric_word r u (hu 2) x k a i j]
  exact div_eq_mul_inv _ _

private theorem ricci (i j : Axis) :
    Rate t (fun s u x => ricci3 ((R s).metric u) x i j) := by
  have hB := metric_inverse hK D
  have hD := metric_gradient hK D
  have hF := flat_connection_second hK D
  have hS : Rate t (fun s u x => radialRicciSecond ((R s).metric u x)⁻¹
      (flatConnectionDerivative ((R s).metric u) x) i j) :=
    ContinuousPhysicalRay.fun_sum Finset.univ fun k _ => ContinuousPhysicalRay.fun_sum Finset.univ fun a _ =>
      (hB k a).mul_rate ((hF k a i j).sub (hF j a i k))
  exact (hS.add (radial_ricci_first_price hB hD i j)).eventuallyEq
    (.of_forall fun s x => (ricci_eventually hK (R s) x i j).symm)

private theorem lapse_covHess (i j : Axis) :
    Rate t (fun s u x => CurvatureChange.hessian ((R s).metric u) ((R s).lapse u) x i j) := by
  have hh := aux_second hK D (true,none) i j
  have hΓ k := radial_christoffel_rate_price (metric_inverse hK D) (metric_gradient hK D) k i j
  refine (hh.sub (ContinuousPhysicalRay.fun_sum Finset.univ fun k _ =>
    (hΓ k).mul (lapse_gradient hK D k) Or.inr)).eventuallyEq
    (.of_forall fun s x => .of_forall fun u => ?_)
  simp only [Pi.sub_apply, CurvatureChange.hessian, Matrix.of_apply, covHess, gammaJet_eq]
  congr 1
  exact congrFun (congrArg (fun f : Function3 => partialD f i) (funext fun y => by
    change _ = partialD (fun x => 1 + auxiliarySlot ((R s).aux u) (true,none) x) j y
    simp only [partialD, fderiv_const_add])) x

private theorem stress_pressure (i j : Axis) :
    Rate t (fun s u x =>
      Hamiltonian.pressure units.gamma ((R s).metric u x) ((R s).momentum u x)
        (velocity ((R s).free u) sc x) (fun k => partialD (position ((R s).free u) sc) k x) i j) := by
  have hH := metric_value hK D
  have hB := metric_inverse hK D
  have hP := momentum hK D
  have ha := fun k : Axis => free_scalar_profile D (some k) [] (by simp)
  have hq := free_scalar_profile D none [] (by simp)
  have hV := volume hK D
  have hVI := volume_inverse hK D
  have hKinetic := radial_kinetic_quadratic_price hH hP
  have hMom := rate_matrix_mul_rate (matrix_rate_mul_coeff hP hH) hP
  have hNormal := (((hMom i j).scale 2).sub
    ((coefficient_dot_rate hH hP).mul (hP i j) Or.inr)).sub
    ((rate_div_const hKinetic 2).mul_coefficient (hB i j))
  have hGrad := radial_gradPair_price hB ha
  have hDyad k l := (ha k).mul (ha l) Or.inr
  have hTrace := (rate_div_const (hGrad.sub (rate_square
    (hq.mul_coefficient hVI))) 4).mul_coefficient (hB i j)
  have hRaised := raised_rate hB hDyad i j
  refine (((hVI.scale units.gamma).mul_rate hNormal).add
    (hV.mul_rate (hTrace.sub (hRaised.scale (1/2))))).eventuallyEq
    (.of_forall fun s x => .of_forall fun u => ?_)
  simp only [Hamiltonian.pressure, Hamiltonian.square, radialKineticQuadratic, Matrix.smul_apply,
    smul_eq_mul, Matrix.sub_apply, Matrix.add_apply, Pi.add_apply, Pi.sub_apply,
    Hamiltonian.dyad, div_eq_mul_inv]
  rw [show (Matrix.of (fun a b => partialD (position ((R s).free u) sc) a x *
    partialD (position ((R s).free u) sc) b x) : Mat3) =
    (fun a b => partialD (position ((R s).free u) sc) a x *
      partialD (position ((R s).free u) sc) b x) from rfl]
  rfl

private theorem tensor_stress (i j : Axis) :
    Rate t (fun s u x => Hamiltonian.stress units (Energy.data ((R s).free u))
        (Energy.potentials ((R s).aux u)) ((R s).lapse u) x i j) := by
  have hB := metric_inverse hK D
  have hH := lapse_covHess hK D
  let Q : MatrixRay ℝ := fun s u x => Matrix.of (ricci3 ((R s).metric u) x)
  have hR (k l : Axis) : Rate t (fun s u x => Q s u x k l) := ricci hK D k l
  have hVolume := coefficient_div_const (volume hK D) units.gamma
  have hLapse := lapse_value hK D
  have hScalar := (rate_div_const (coefficient_dot_rate hB hR) 2).mul_coefficient (hB i j)
  have hCurvature := (raised_rate hB hR i j).sub hScalar
  have hHess := ((coefficient_dot_rate hB hH).mul_coefficient (hB i j)).sub (raised_rate hB hH i j)
  have hPressure := stress_pressure hK D i j
  exact (hVolume.mul_rate ((hLapse.mul_rate hCurvature).add hHess)).add (hLapse.mul_rate hPressure)

theorem tensor_momentum (i j : Axis) :
    Rate t (fun s u x => units.kappa * ((R s).gen u x).momentum i j) :=
  ((momentum_transport hK D i j).sub (tensor_stress hK D i j)).scale units.kappa

end QG.Scalar.Geometry.Dirichlet.RateContinuity
