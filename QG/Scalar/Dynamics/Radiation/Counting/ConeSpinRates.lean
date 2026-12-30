import QG.Scalar.Dynamics.Radiation.Counting.ConeFrameRates
import QG.Scalar.Dynamics.Radiation.Counting.ConeIntegral

/-! The strong spinor derivative, the matter term and their integrated squares. -/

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

private theorem cone_spinor_coeff (r : SpinIndex) :
    Coefficient (fun p x => coneSpinor p x r) :=
  (Coefficient.uniform (analyticAt_pi_iff.mp
    (show AnalyticAt ℝ (fun p : ConeInput => p.1.2) 0 from analyticAt_snd.comp analyticAt_fst) r)).add
    (Coefficient.potential (analyticAt_pi_iff.mp
      (show AnalyticAt ℝ (fun p : ConeInput => p.2) 0 from analyticAt_snd) r) rfl)

private theorem cone_pauli_coeff (i : Axis) (r : SpinIndex) :
    Coefficient (fun p x => (pauli i *ᵥ coneSpinor p x) r) := by
  simp only [Matrix.mulVec, dotProduct]
  exact Coefficient.sum _ fun t _ => (Coefficient.const _).mul (cone_spinor_coeff t)

namespace ConeFrame

variable {c : Constants} (A : ConeFrame c)

private theorem cov_rate (i : Axis) (r : SpinIndex) :
    ConeRate (fun p : ConeInput => fun x => covSpin
      (omega (coneMetric c p.1.1) (A.F p.1.1) (A.e p.1.1)) (coneSpinor p) i x r) := by
  simp only [covSpin, Pi.add_apply, Matrix.mulVec, dotProduct]
  exact (ConeRate.gradient (cone_spinor_coeff r) i).add (ConeRate.sum _ fun t _ =>
    (A.lift_rate i r t).mul_right (cone_spinor_coeff t))

theorem derivative_rate (a : Axis) (r : SpinIndex) :
    ConeRate (fun p x => A.U p x a r) := by
  have htr : ConeRate (fun p : ConeInput => fun x =>
      (frameStress c (coneMetric c p.1.1) (coneMomentum c p.1.1) (A.F p.1.1) x).trace) :=
    ConeRate.sum _ fun i _ => A.stress_rate i i
  simp only [U, witDerivative, deformSpin, frameSpin, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_apply, div_eq_mul_inv]
  refine (ConeRate.sum _ fun i _ => (A.cov_rate i r).mul_left (A.inverse_coeff i a)).add ?_
  apply ConeRate.mul_left _ (.const _)
  exact ConeRate.sum _ fun j _ => ((A.stress_rate a j).sub
    ((htr.mul_right (.const _)).mul_right (.const _))).mul_right (cone_pauli_coeff j r)

theorem dirac_rate (r : SpinIndex) : ConeRate (fun p x => pauliSum (A.U p x) r) := by
  simp only [pauliSum, Finset.sum_apply, Matrix.mulVec, dotProduct]
  exact ConeRate.sum _ fun i _ => ConeRate.sum _ fun t _ =>
    (A.derivative_rate i t).mul_left (.const _)

private theorem matter_rate (r : SpinIndex) : ConeRate (fun p x => A.matter p x r) := by
  have hπ : ConeRate (fun p : ConeInput => conePi c p.1.1) :=
    .of_analytic (((fieldRate c (.inr (.inr (.inl ())))).analyticAt _).comp
      (analyticAt_fst.comp analyticAt_fst))
  have hG (i : Axis) : ConeRate (fun p : ConeInput => coneGrad c p.1.1 i) :=
    .of_analytic (((fieldRate c (.inr (.inr (.inr (.inl i))))).analyticAt _).comp
      (analyticAt_fst.comp analyticAt_fst))
  simp only [matter, matterSpin, div_eq_mul_inv, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine (((hπ.mul_right ((density_coeff c).inv
    (Real.sqrt_pos.mpr (fieldValues_origin_det c)).ne'))).mul_right (cone_spinor_coeff r)).add ?_
  exact ConeRate.sum _ fun a _ => (ConeRate.sum _ fun i _ =>
    (hG i).mul_left (A.inverse_coeff i a)).mul_right (cone_pauli_coeff a r)

/-- The exact identity will be continued in the strong norm. Each
square is the product of two L² functions, including the volume factor. -/
theorem integral : ConeIntegral A.density := by
  have hd := density_coeff c
  have hm := hd.mul (Coefficient.const (c.gamma/8))
  have h₁ := ConeIntegral.sum fun i => ConeIntegral.sum fun r =>
    ((A.derivative_rate i r).mul_left hd).pair (A.derivative_rate i r)
  have h₂ := ConeIntegral.sum fun r => ((A.dirac_rate r).mul_left hd).pair (A.dirac_rate r)
  have h₃ := ConeIntegral.sum fun r => ((A.matter_rate r).mul_left hm).pair (A.matter_rate r)
  unfold density spinSquare
  simp only [dotProduct, mul_add, mul_sub, Finset.mul_sum, ← mul_assoc]
  exact (h₁.sub h₂).add h₃

end ConeFrame

end QG.Scalar.Dynamics.Radiation
