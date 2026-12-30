import QG.Geometry.Hamiltonian.CurvatureBulk
import QG.Geometry.Hamiltonian.ConnectionSeries
import QG.Geometry.Constraints.FrameGerm
import QG.Boson.Symbol.CubicJet

/-! The spatial metric jet of real Schwartz data in the complex ADM
symbol. This includes the differentiated inverse in both Ricci terms. -/

noncomputable section
open Filter Matrix
open scoped Topology Matrix.Norms.Elementwise

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Geometry
open private smooth_inverse from QG.Geometry.Hamiltonian.CurvatureBulk
open private connectionNumerator connectionJet connectionDerivativeJet from QG.Boson.Symbol.Curvature

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private abbrev castMetric (A : Mat3) : MetricMatrix := Complex.ofRealHom.mapMatrix A

private theorem castMetric_inv (A : Mat3) :
    castMetric A⁻¹ = (castMetric A)⁻¹ := by
  simp only [castMetric, Matrix.inv_def, Ring.inverse_eq_inv,
    RingHom.mapMatrix_apply, Matrix.map_smul' _ _ _ (map_mul _), map_inv₀, RingHom.map_det]
  congr 1
  exact Complex.ofRealHom.map_adjugate A

private theorem castMetric_connection (h : Metric3) (x : Space3) (a i j : Axis) :
    connectionJet (castMetric (h x)⁻¹) (fun d => castMetric (matD h d x)) a i j =
      (gamma3 h x a i j : ℂ) := by
  simp only [connectionJet, connectionNumerator, gamma3, castMetric,
    RingHom.mapMatrix_apply, Matrix.map_apply, matD_apply, Complex.ofRealHom_eq_coe,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_add]

private theorem pulse_inverse_derivative {h : Metric3} (hh : MatSmooth 1 h)
    (hp : ∀ x, 0 < (h x).det) (k : Axis) (x : Space3) :
    matD (fun y => (h y)⁻¹) k x = -((h x)⁻¹ * matD h k x * (h x)⁻¹) := by
  have hu (y : Space3) : IsUnit (h y).det := isUnit_iff_ne_zero.mpr (hp y).ne'
  have hprod : matD h k x * (h x)⁻¹ + h x * matD (fun y => (h y)⁻¹) k x = 0 := by
    rw [← matD_mul hh (smooth_inverse hh hp),
      show (fun y => h y * (h y)⁻¹) = (fun _ => 1) from funext fun y => mul_nonsing_inv _ (hu y),
      matD_const]
  calc
    _ = (h x)⁻¹ * (h x * matD (fun y => (h y)⁻¹) k x) := by
      rw [← mul_assoc, nonsing_inv_mul _ (hu x), one_mul]
    _ = _ := by rw [eq_neg_of_add_eq_zero_right hprod, mul_neg, mul_assoc]

private theorem castMetric_connection_derivative {h : Metric3} (hh : MatSmooth 2 h)
    (hp : ∀ x, 0 < (h x).det) (x : Space3) (d a i j : Axis) :
    connectionDerivativeJet (castMetric (h x)⁻¹) (fun k => castMetric (matD h k x))
      (fun k l => castMetric (matD (matD h l) k x)) d a i j =
      (partialD (fun y => gamma3 h y a i j) d x : ℂ) := by
  have h₁ := hh.of_le (by decide : 1 ≤ 2)
  have hB (b : Axis) : DifferentiableAt ℝ (fun y => (h y)⁻¹ a b) x :=
    (smooth_inverse h₁ hp).differentiable le_rfl a b x
  have hG (b : Axis) := flatGamma_diff hh b i j x
  have hI (b : Axis) : partialD (fun y => (h y)⁻¹ a b) d x =
      (-((h x)⁻¹ * matD h d x * (h x)⁻¹)) a b :=
    congrArg (fun A : Mat3 => A a b) (pulse_inverse_derivative h₁ hp d x)
  have hI' : -(castMetric (h x)⁻¹ * castMetric (matD h d x) * castMetric (h x)⁻¹) =
      castMetric (-((h x)⁻¹ * matD h d x * (h x)⁻¹)) := by
    simp only [castMetric, map_mul, map_neg]
  rw [show (fun y => gamma3 h y a i j) =
      (fun y => ∑ b, (h y)⁻¹ a b * flatGamma h b i j y) from funext (gamma_formula h a i j)]
  rw [partialD_sum _ (f := fun b y => (h y)⁻¹ a b * flatGamma h b i j y)
    (fun b _ => (hB b).mul (hG b)), Complex.ofReal_sum]
  unfold connectionDerivativeJet
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  rw [partialD_mul (hB b) (hG b),hI,partialD_flatGamma hh,hI']
  simp only [connectionNumerator, castMetric, RingHom.mapMatrix_apply,
    Matrix.map_apply, matD_apply, flatGamma, entryD, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofRealHom_eq_coe]
  ring

private theorem castMetric_curvature {h : Metric3} (hh : MatSmooth 2 h)
    (hp : ∀ x, 0 < (h x).det) (x : Space3) :
    curvatureJet (castMetric (h x)) (fun k => castMetric (matD h k x))
      (fun k l => castMetric (matD (matD h l) k x)) = (curvatureVolume h x : ℂ) := by
  have hdet : (castMetric (h x)).det ^ (1 / 2 : ℂ) = (Real.sqrt (h x).det : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (hp x).le,
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    exact congrArg (· ^ (1 / 2 : ℂ)) (Complex.ofRealHom.map_det (h x)).symm
  simp only [curvatureJet, hdet, ← castMetric_inv, castMetric_connection,
    castMetric_connection_derivative hh hp, curvatureVolume, scalar3, ricci3,
    Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_sub,Complex.ofReal_add]
  rfl

private theorem pulse_first_metric (q : TT) (t : ℝ) (d : Axis) (x : Space3) :
    matD (pureMetric q t) d x = t • matD (tensorAt q) d x := by
  ext i j
  change partialD (fun y => (1 : Mat3) i j + t * q.val i j y) d x =
    t * partialD (fun y => q.val i j y) d x
  rw [show partialD (fun y => (1 : Mat3) i j + t * q.val i j y) d x =
    partialD (fun y => t * q.val i j y) d x by simp only [partialD, fderiv_const_add],
    partialD_scale]

private theorem pulse_second_metric (q : TT) (t : ℝ) (e d : Axis) (x : Space3) :
    matD (matD (pureMetric q t) d) e x = t • matD (matD (tensorAt q) d) e x := by
  rw [funext (pulse_first_metric q t d)]
  ext i j
  exact congrFun (partialD_scale t (fun y => matD (tensorAt q) d y i j) e) x

private theorem castMetric_smul (t : ℝ) (A : Mat3) :
    castMetric (t • A) = (t : ℂ) • castMetric A := by
  ext i j
  exact Complex.ofReal_mul t (A i j)

/-- Matching at the analytic germ suffices for the third coefficient.
The spacetime derivatives use only the original smoothness in space. -/
theorem pulse_curvature_germ (q : TT) (x : Space3) :
    (fun t : ℝ => (curvatureVolume (pureMetric q t) x : ℂ)) =ᶠ[𝓝 0]
      fun t : ℝ => curvatureJet (1 + (t : ℂ) • castMetric (tensorAt q x))
        ((t : ℂ) • (fun d => castMetric (matD (tensorAt q) d x)))
        ((t : ℂ) • (fun e d => castMetric (matD (matD (tensorAt q) d) e x))) := by
  have h := pureMetric_germ q
  filter_upwards [h.smooth₂,h.positive_det] with t hs hd
  rw [← castMetric_curvature hs hd]
  have h₀ : castMetric (pureMetric q t x) = 1 + (t : ℂ) • castMetric (tensorAt q x) := by
    rw [← castMetric_smul]
    simp only [pureMetric,castMetric,map_add,map_one]
  simp only [h₀,pulse_first_metric,pulse_second_metric,castMetric_smul]
  rfl

end QG.Scalar.Dynamics.Radiation
