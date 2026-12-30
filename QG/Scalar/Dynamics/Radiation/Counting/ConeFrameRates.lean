import QG.Scalar.Dynamics.Radiation.Counting.ConeFields
import QG.Scalar.Geometry.Dirichlet.FieldResidual

/-! Analytic H² connection and stress in an unweighted coframe. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel QG.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Matrix
open private MatrixFamily.det MatrixFamily.inv from QG.Scalar.Geometry.Dirichlet.DensityCoefficients

namespace ConeFrame

variable {c : Constants} (A : ConeFrame c)

private theorem metric_coeff (c : Constants) (i j : Axis) :
    Coefficient (fun p : ConeInput => fun x => coneMetric c p.1.1 x i j) :=
  ((fieldValueFamily c).metric i j).comp (analyticAt_fst.comp analyticAt_fst) rfl

theorem density_coeff (c : Constants) :
    Coefficient (fun p : ConeInput => fun x => Real.sqrt (coneMetric c p.1.1 x).det) :=
  (MatrixFamily.det (A := fun p : ConeInput => coneMetric c p.1.1)
    (metric_coeff c)).sqrt (fieldValues_origin_det c)

private theorem frame_coeff (i j : Axis) :
    Coefficient (fun p : ConeInput => fun x => A.F p.1.1 x i j) :=
  (A.coefficient i j).comp (analyticAt_fst.comp analyticAt_fst) rfl

theorem inverse_coeff (i j : Axis) :
    Coefficient (fun p : ConeInput => fun x => A.e p.1.1 x i j) :=
  MatrixFamily.inv (A := fun p : ConeInput => A.F p.1.1) A.frame_coeff
    (by change (A.F 0 0).det ≠ 0; rw [A.origin,det_one]; exact one_ne_zero) i j

private theorem christ_rate (c : Constants) (i j k : Axis) :
    ConeRate (fun p : ConeInput => fun x => christ (coneMetric c p.1.1) i x j k) := by
  have hI := MatrixFamily.inv (A := fun p : ConeInput => coneMetric c p.1.1)
    (metric_coeff c) (fieldValues_origin_det c).ne'
  simp only [christ, Matrix.of_apply, gamma3, div_eq_mul_inv]
  apply ConeRate.mul_right _ (.const _)
  apply ConeRate.sum
  intro b _
  exact (((ConeRate.gradient (metric_coeff c b k) i).add
    (ConeRate.gradient (metric_coeff c b i) k)).sub
    (ConeRate.gradient (metric_coeff c i k) b)).mul_left (hI j b)

private theorem omega_rate (i a b : Axis) :
    ConeRate (fun p : ConeInput => fun x =>
      omega (coneMetric c p.1.1) (A.F p.1.1) (A.e p.1.1) i x a b) := by
  simp only [omega, Matrix.mul_apply, Matrix.sub_apply, matD_apply]
  exact ConeRate.sum _ fun j _ => ((ConeRate.sum _ fun k _ =>
    (christ_rate c i k j).mul_left (A.frame_coeff a k)).sub
      (ConeRate.gradient (A.frame_coeff a j) i)).mul_right (A.inverse_coeff j b)

theorem lift_rate (i : Axis) (r t : SpinIndex) :
    ConeRate (fun p : ConeInput => fun x => spinLift
      (omega (coneMetric c p.1.1) (A.F p.1.1) (A.e p.1.1) i x) r t) := by
  simp only [spinLift, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact (ConeRate.sum _ fun a _ => ConeRate.sum _ fun b _ =>
    (A.omega_rate i a b).mul_right (.const _)).mul_left (.const _)

theorem stress_rate (a b : Axis) :
    ConeRate (fun p : ConeInput => fun x =>
      frameStress c (coneMetric c p.1.1) (coneMomentum c p.1.1) (A.F p.1.1) x a b) := by
  have hP (i j : Axis) : ConeRate (fun p : ConeInput => fun x => coneMomentum c p.1.1 x i j) :=
    .of_analytic ((fieldRate c (.inr (.inl (i,j)))).analyticAt _ |>.comp
      (analyticAt_fst.comp analyticAt_fst))
  simp only [frameStress, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply]
  apply ConeRate.mul_left _ ((Coefficient.const c.gamma).div (density_coeff c)
    (Real.sqrt_pos.mpr (fieldValues_origin_det c)).ne')
  exact ConeRate.sum _ fun j _ => (ConeRate.sum _ fun k _ =>
    (hP k j).mul_left (A.frame_coeff a k)).mul_right (A.frame_coeff b j)

end ConeFrame

end QG.Scalar.Dynamics.Radiation
