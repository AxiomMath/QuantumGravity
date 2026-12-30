import QG.Scalar.Geometry.Spacetime.GaugeCurvature
import QG.Scalar.Geometry.Spacetime.GaugeScalar
import QG.ScalarModel.Transport

/-! Covariance of the Einstein-scalar equations and the gauge transport contract. -/

noncomputable section
open QG.ScalarModel Matrix
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
namespace Gauge

private theorem contract_trace (A B : Tensor) : contract A B = (Aᵀ * B).trace := by
  simp only [contract, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem contract_pull (J g T : Tensor) (hJ : IsUnit J.det) (hg : gᵀ = g) :
    contract (Jᵀ * g * J)⁻¹ (Jᵀ * T * J) = contract g⁻¹ T := by
  have hG : (Jᵀ * g * J)ᵀ = Jᵀ * g * J := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hg, Matrix.mul_assoc]
  rw [contract_trace, contract_trace, Matrix.transpose_nonsing_inv, hG,
    Matrix.transpose_nonsing_inv, hg, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have he :
      J⁻¹ * (g⁻¹ * (Jᵀ)⁻¹) * (Jᵀ * T * J) = J⁻¹ * (g⁻¹ * T * J) := calc
    _ = J⁻¹ * (g⁻¹ * ((Jᵀ)⁻¹ * Jᵀ) * T * J) := by noncomm_ring
    _ = _ := by
      rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose J hJ), Matrix.mul_one]
  rw [he, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hJ, Matrix.mul_one]

private theorem raise_pull (J g T : Tensor) (hJ : IsUnit J.det) :
    raise (Jᵀ * g * J) (Jᵀ * T * J) = J⁻¹ * raise g T * (Jᵀ)⁻¹ := by
  unfold raise
  simp only [Matrix.mul_inv_rev]
  calc
    _ = J⁻¹ * g⁻¹ * ((Jᵀ)⁻¹ * Jᵀ) * T * (J * J⁻¹) * g⁻¹ * (Jᵀ)⁻¹ := by noncomm_ring
    _ = _ := by
      rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_transpose J hJ), Matrix.mul_nonsing_inv _ hJ,
        Matrix.mul_one, Matrix.mul_one]
      noncomm_ring

private theorem subtract_trace_pull (J g A : Tensor) (hJ : IsUnit J.det) (hg : gᵀ = g) :
    Jᵀ * A * J - (contract (Jᵀ * g * J)⁻¹ (Jᵀ * A * J) / 2) • (Jᵀ * g * J) =
      Jᵀ * (A - (contract g⁻¹ A / 2) • g) * J := by
  rw [contract_pull J g A hJ hg, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

private theorem pullEin {u : Four → Four} {g : Metric4}
    (hu : ContDiff ℝ 3 u) (hg : SmoothMatrix 2 g) (hs : ∀ p, (g p)ᵀ = g p)
    (hJ : ∀ p, IsUnit (jacobian u p).det) (hn : ∀ p, IsUnit (g p).det) (x : Four) :
    ein (pullMetric u g) x = (jacobian u x)ᵀ * ein g (u x) * jacobian u x := by
  unfold ein
  rw [pullMetric_ricci hu hg hs hJ hn]
  exact subtract_trace_pull _ _ _ (hJ x) (hs (u x))

private theorem pullStress {u : Four → Four} {g : Metric4} {φ : Function4}
    (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ) (hs : ∀ p, (g p)ᵀ = g p)
    (x : Four) (hJ : IsUnit (jacobian u x).det) :
    stress (pullMetric u g) (φ ∘ u) x =
      (jacobian u x)ᵀ * stress g φ (u x) * jacobian u x := by
  change scalarGradientSquare (φ ∘ u) x - (contract (pullMetric u g x)⁻¹
      (scalarGradientSquare (φ ∘ u) x) / 2) • pullMetric u g x =
    (jacobian u x)ᵀ * (scalarGradientSquare φ (u x) -
      (contract (g (u x))⁻¹ (scalarGradientSquare φ (u x)) / 2) • g (u x)) * jacobian u x
  rw [pullGradientSquare hu hφ]
  exact subtract_trace_pull _ _ _ hJ (hs (u x))

theorem fieldEq_pullback (c : Constants) {u : Four → Four} {g : Metric4} {φ : Function4}
    (hu : ContDiff ℝ 3 u) (hg : SmoothMatrix 2 g) (hφ : ContDiff ℝ 2 φ)
    (hs : ∀ p, (g p)ᵀ = g p)
    (hJ : ∀ p, IsUnit (jacobian u p).det) (hn : ∀ p, IsUnit (g p).det) (x : Four) :
    fieldEq c (pullMetric u g) (φ ∘ u) x =
      ((jacobian u x)⁻¹ * (fieldEq c g φ (u x)).1 * ((jacobian u x)ᵀ)⁻¹,
        (fieldEq c g φ (u x)).2) := by
  have hu₁ : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hu₂ : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  let J := jacobian u x
  apply Prod.ext
  · change raise (pullMetric u g x)
      ((-c.gamma⁻¹) • ein (pullMetric u g) x + (2 : ℝ)⁻¹ • stress (pullMetric u g) (φ ∘ u) x) =
      J⁻¹ * raise (g (u x)) ((-c.gamma⁻¹) • ein g (u x) + (2 : ℝ)⁻¹ • stress g φ (u x)) * (Jᵀ)⁻¹
    rw [pullEin hu hg hs hJ hn, pullStress hu₁ hφ₁ hs x (hJ x)]
    have he : Jᵀ * ((-c.gamma⁻¹) • ein g (u x) + (2 : ℝ)⁻¹ • stress g φ (u x)) * J =
        (-c.gamma⁻¹) • (Jᵀ * ein g (u x) * J) + (2 : ℝ)⁻¹ • (Jᵀ * stress g φ (u x) * J) := by
      rw [Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    change raise (Jᵀ * g (u x) * J) _ = _
    rw [← he, raise_pull J _ _ (hJ x)]
  · change box (pullMetric u g) (φ ∘ u) x = box g φ (u x)
    rw [box_eq_contract, box_eq_contract,
      pullScalarHessian hu₂ (hg.of_le (by decide)) hφ hs x (hJ x) (hn (u x))]
    exact contract_pull J _ _ (hJ x) (hs (u x))

end Gauge

/-- The equations and readout statistics transport along a smooth zero-end gauge change. -/
theorem properFlow {c : Constants} (x : Realized c) : Transport.changeGauge x := by
  intro u P Q hu g φ hs hfield
  constructor
  · intro p
    have hmetric : (fun p => Matrix.of fun i j => metricPair (g (u p))
        (fderiv ℝ u p (unit4 i)) (fderiv ℝ u p (unit4 j))) = Gauge.pullMetric u g :=
      funext fun p => (Gauge.pullMetric_eq u g p).symm
    rw [hmetric, Gauge.fieldEq_pullback c (hu.1 3).1
      (Gauge.SmoothMatrix.of_contDiff (hs 2).1) (hs 2).2 (fun p => (hfield p).2.2)
      (Gauge.jacobian_isUnit (hu.1 1).1 (hu.1 1).2)
      (fun p => isUnit_iff_ne_zero.mpr (hfield p).2.1.ne) p, (hfield (u p)).1]
    simp
  · exact fun F => ⟨F ∘ u, fun _ => rfl, fun ρ p => by
      change ρ.read (F (u (u.symm p))) = ρ.read (F p)
      rw [u.apply_symm_apply]⟩

end QG.Scalar.Geometry
