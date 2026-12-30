import QG.Scalar.Geometry.Radial.Regularity.RadialEntranceGenerator
import QG.Scalar.Geometry.Radial.Regularity.RadialHighTensorStress

/-! Strong entrance-ray regularity of the actual native tensor stress and momentum. -/

noncomputable section
open Filter Matrix Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.Dirichlet.EntrancePhysical
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical

open private gammaJet gammaJet_eq from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedMomentum
open private flatConnection_metric_word from QG.Scalar.Geometry.Radial.Evolution.RadialSelectedScalarSource

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

private theorem coeff_mul_matrix_rate {B P : (ℝ → Space3 → Mat3)} (hB : ∀ i j, Coeff (fun s x => B s x i j))
    (hP : ∀ i j, Rate (fun s x => P s x i j)) (i j : Axis) :
    Rate (fun s x => (B s x * P s x) i j) := by
  simp only [Matrix.mul_apply]
  exact SmoothRay.fun_sum Finset.univ fun k _ => (hB i k).mul_rate (hP k j)

private theorem matrix_rate_mul_coeff {B P : (ℝ → Space3 → Mat3)} (hP : ∀ i j, Rate (fun s x => P s x i j))
    (hB : ∀ i j, Coeff (fun s x => B s x i j)) (i j : Axis) :
    Rate (fun s x => (P s x * B s x) i j) := by
  simp only [Matrix.mul_apply]
  exact SmoothRay.fun_sum Finset.univ fun k _ => (hP i k).mul_coefficient (hB k j)

private theorem rate_matrix_mul_rate {P Q : (ℝ → Space3 → Mat3)} (hP : ∀ i j, Rate (fun s x => P s x i j))
    (hQ : ∀ i j, Rate (fun s x => Q s x i j)) (i j : Axis) :
    Rate (fun s x => (P s x * Q s x) i j) := by
  simp only [Matrix.mul_apply]
  exact SmoothRay.fun_sum Finset.univ (fun k _ => (hP i k).mul (hQ k j) Or.inr)

private theorem coefficient_dot_rate {B P : (ℝ → Space3 → Mat3)} (hB : ∀ i j, Coeff (fun s x => B s x i j))
    (hP : ∀ i j, Rate (fun s x => P s x i j)) :
    Rate (fun s x => dot3 (B s x) (P s x)) := by
  exact SmoothRay.fun_sum Finset.univ (fun i _ =>
    SmoothRay.fun_sum Finset.univ (fun j _ => (hB i j).mul_rate (hP i j)))

private theorem rate_dot_rate {P Q : (ℝ → Space3 → Mat3)} (hP : ∀ i j, Rate (fun s x => P s x i j))
    (hQ : ∀ i j, Rate (fun s x => Q s x i j)) :
    Rate (fun s x => dot3 (P s x) (Q s x)) := by
  exact SmoothRay.fun_sum Finset.univ (fun i _ =>
    SmoothRay.fun_sum Finset.univ (fun j _ => (hP i j).mul (hQ i j) Or.inr))

private theorem rate_square {f : (ℝ → Function3)} (hf : Rate f) :
    Rate (fun s x => f s x ^ 2) := by
  simp only [pow_two]
  change Rate (f * f)
  exact hf.mul hf Or.inr

private theorem rate_div_const {f : (ℝ → Function3)} (hf : Rate f) (r : ℝ) :
    Rate (fun s x => f s x / r) := by
  have he : (fun s x => f s x / r) = r⁻¹ • f := by
    funext s x
    change f s x / r = r⁻¹ * f s x
    rw [div_eq_mul_inv, mul_comm]
  rw [he]
  exact hf.scale r⁻¹

private theorem coefficient_div_const {f : (ℝ → Function3)} (hf : Coeff f) (r : ℝ) :
    Coeff (fun s x => f s x / r) := by
  have he : (fun s x => f s x / r) = r⁻¹ • f := by
    funext s x
    change f s x / r = r⁻¹ * f s x
    rw [div_eq_mul_inv, mul_comm]
  rw [he]
  exact hf.scale r⁻¹

private theorem radial_flat_connection_price {D : (ℝ → Space3 → Axis → Mat3)}
    (hD : ∀ k i j, Rate (fun s x => D s x k i j))
    (a i j : Axis) :
    Rate (fun s x =>
      (D s x i a j + D s x j a i - D s x a i j) / 2) :=
  rate_div_const (((hD i a j).add (hD j a i)).sub (hD a i j)) 2

private theorem radial_christoffel_rate_price {B : (ℝ → Space3 → Mat3)} {D : (ℝ → Space3 → Axis → Mat3)}
    (hB : ∀ i j, Coeff (fun s x => B s x i j))
    (hD : ∀ k i j, Rate (fun s x => D s x k i j)) (a i j : Axis) :
    Rate (fun s x => gammaJet (B s x) (D s x) a i j) :=
  SmoothRay.fun_sum Finset.univ fun b _ =>
    (hB a b).mul_rate (radial_flat_connection_price hD b i j)

private theorem radial_christoffel_product_price {B : (ℝ → Space3 → Mat3)} {D : (ℝ → Space3 → Axis → Mat3)}
    (hB : ∀ i j, Rate (fun s x => B s x i j))
    (hD : ∀ k i j, Rate (fun s x => D s x k i j)) (a i j : Axis) :
    Rate (fun s x => gammaJet (B s x) (D s x) a i j) :=
  SmoothRay.fun_sum Finset.univ fun b _ =>
    (hB a b).mul (radial_flat_connection_price hD b i j) Or.inr

private theorem radial_ricci_first_price {B : (ℝ → Space3 → Mat3)} {D : (ℝ → Space3 → Axis → Mat3)}
    (hB : ∀ i j, Coeff (fun s x => B s x i j))
    (hD : ∀ k i j, Rate (fun s x => D s x k i j)) (i j : Axis) :
    Rate (fun s x => radialRicciFirst (B s x) (D s x) i j) := by
  have h1 (k a b : Axis) : Rate (fun s x => (-(B s x * D s x k * B s x)) a b) := by
    simp only [Matrix.neg_apply]
    change Rate (-(fun s x => (B s x * D s x k * B s x) a b))
    simpa only [neg_one_smul] using
      (matrix_rate_mul_coeff (coeff_mul_matrix_rate hB (hD k)) hB a b).scale (-1)
  exact SmoothRay.fun_sum Finset.univ fun k _ =>
    ((radial_christoffel_product_price (h1 k) hD k i j).sub
      (radial_christoffel_product_price (h1 j) hD k i k)).add
      (SmoothRay.fun_sum Finset.univ fun l _ =>
        ((radial_christoffel_rate_price hB hD k k l).mul
          (radial_christoffel_rate_price hB hD l i j) Or.inr).sub
        ((radial_christoffel_rate_price hB hD k j l).mul
          (radial_christoffel_rate_price hB hD l i k) Or.inr))

private theorem radial_kinetic_quadratic_price {H P : (ℝ → Space3 → Mat3)} (hH : ∀ i j, Coeff (fun s x => H s x i j))
    (hP : ∀ i j, Rate (fun s x => P s x i j)) :
    Rate (fun s x => radialKineticQuadratic (H s x) (P s x)) :=
  (rate_dot_rate hP (matrix_rate_mul_coeff
    (coeff_mul_matrix_rate hH hP) hH)).sub
      (rate_div_const (rate_square (coefficient_dot_rate hH hP)) 2)

private theorem radial_gradPair_price {B : (ℝ → Space3 → Mat3)} {a : Axis → (ℝ → Function3)}
    (hB : ∀ i j, Coeff (fun s x => B s x i j))
    (ha : ∀ i, Rate (a i)) :
    Rate (fun s x => gradPair (B s x) (fun i => a i s x)) :=
  SmoothRay.fun_sum Finset.univ fun i _ => SmoothRay.fun_sum Finset.univ fun j _ =>
    ((hB i j).mul_rate (ha i)).mul (ha j) Or.inr

private theorem raised_rate {B S : (ℝ → Space3 → Mat3)}
    (hB : ∀ i j, Coeff (fun s x => B s x i j))
    (hS : ∀ i j, Rate (fun s x => S s x i j)) (i j : Axis) :
    Rate (fun s x => Hamiltonian.raised (B s x) (S s x) i j) := by
  exact SmoothRay.fun_sum Finset.univ fun k _ => SmoothRay.fun_sum Finset.univ fun l _ =>
    ((hB i k).mul (hB j l) False.elim).mul_rate (hS k l)


variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}
  (hK : IsCompact K) (r : SelectedScalarDirection A K C)


include hK

private theorem flat_connection_second (k a i j : Axis) :
    Rate (fun u x => flatConnectionDerivative (r.metric u) x k a i j) := by
  have h₁ := metric_word hK r [k,i] (by simp) (by simp) a j
  have h₂ := metric_word hK r [k,j] (by simp) (by simp) a i
  have h₃ := metric_word hK r [k,a] (by simp) (by simp) i j
  refine (rate_div_const ((h₁.add h₂).sub h₃) 2).eventuallyEq ?_
  filter_upwards [r.metric_smooth_near hK] with u hu
  intro x
  rw [flatConnection_metric_word r u (hu 2) x k a i j]
  exact div_eq_mul_inv _ _

private theorem ricci (i j : Axis) :
    Rate (fun u x => ricci3 (r.metric u) x i j) := by
  have hB := metric_inverse hK r
  have hD := metric_gradient hK r
  have hF := flat_connection_second hK r
  have hS : Rate (fun u x => radialRicciSecond (r.metric u x)⁻¹
      (flatConnectionDerivative (r.metric u) x) i j) :=
    SmoothRay.fun_sum Finset.univ fun k _ => SmoothRay.fun_sum Finset.univ fun a _ =>
      (hB k a).mul_rate ((hF k a i j).sub (hF j a i k))
  exact (hS.add (radial_ricci_first_price hB hD i j)).eventuallyEq
    (by
      filter_upwards [r.metric_smooth_near hK, (r.stationary hK).2] with u hu hSta
      intro x
      exact (radial_ricci_jet_split _ (hu 2) (hSta.margins x).1.det_pos.ne' i j).symm)

private theorem lapse_covHess (i j : Axis) :
    Rate (fun u x => CurvatureChange.hessian (r.metric u) (r.lapse u) x i j) := by
  have hh := aux_second hK r (true,none) i j
  have hΓ k := radial_christoffel_rate_price (metric_inverse hK r) (metric_gradient hK r) k i j
  refine (hh.sub (SmoothRay.fun_sum Finset.univ fun k _ =>
    (hΓ k).mul (lapse_gradient hK r k) Or.inr)).eventuallyEq
    (.of_forall fun u x => ?_)
  simp only [Pi.sub_apply, CurvatureChange.hessian, Matrix.of_apply, covHess, gammaJet_eq]
  congr 1
  exact congrFun (congrArg (fun f : Function3 => partialD f i) (funext fun y => by
    change _ = partialD (fun x => 1 + auxiliarySlot (r.aux u) (true,none) x) j y
    simp only [partialD, fderiv_const_add])) x

private theorem stress_pressure (i j : Axis) :
    Rate (fun u x =>
      Hamiltonian.pressure units.gamma (r.metric u x) (r.momentum u x)
        (velocity (r.free u) sc x) (fun k => partialD (position (r.free u) sc) k x) i j) := by
  have hH := metric_value hK r
  have hB := metric_inverse hK r
  have hP := momentum hK r
  have ha := fun k : Axis => free_scalar_profile r (some k) [] (by simp)
  have hq := free_scalar_profile r none [] (by simp)
  have hV := volume hK r
  have hVI := volume_inverse hK r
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
    (.of_forall fun u x => ?_)
  simp only [Hamiltonian.pressure, Hamiltonian.square, radialKineticQuadratic, Matrix.smul_apply,
    smul_eq_mul, Matrix.sub_apply, Matrix.add_apply, Pi.add_apply, Pi.sub_apply,
    Hamiltonian.dyad, div_eq_mul_inv]
  rw [show (Matrix.of (fun a b => partialD (position (r.free u) sc) a x *
    partialD (position (r.free u) sc) b x) : Mat3) =
    (fun a b => partialD (position (r.free u) sc) a x *
      partialD (position (r.free u) sc) b x) from rfl]
  rfl

private theorem tensor_stress (i j : Axis) :
    Rate (fun u x => Hamiltonian.stress units (Energy.data (r.free u))
        (Energy.potentials (r.aux u)) (r.lapse u) x i j) := by
  have hB := metric_inverse hK r
  have hH := lapse_covHess hK r
  let Q : (ℝ → Space3 → Mat3) := fun u x => Matrix.of (ricci3 (r.metric u) x)
  have hR (k l : Axis) : Rate (fun u x => Q u x k l) := ricci hK r k l
  have hVolume := coefficient_div_const (volume hK r) units.gamma
  have hLapse := lapse_value hK r
  have hScalar := (rate_div_const (coefficient_dot_rate hB hR) 2).mul_coefficient (hB i j)
  have hCurvature := (raised_rate hB hR i j).sub hScalar
  have hHess := ((coefficient_dot_rate hB hH).mul_coefficient (hB i j)).sub (raised_rate hB hH i j)
  have hPressure := stress_pressure hK r i j
  exact (hVolume.mul_rate ((hLapse.mul_rate hCurvature).add hHess)).add (hLapse.mul_rate hPressure)

theorem tensor_momentum (i j : Axis) :
    Rate (fun u x => units.kappa * (r.gen u x).momentum i j) :=
  ((momentum_transport hK r i j).sub (tensor_stress hK r i j)).scale units.kappa

end QG.Scalar.Geometry.Dirichlet.EntrancePhysical
