import QG.Scalar.Geometry.Spacetime.IsometryConnection

/-! The local Euler transformation law before imposing the field equations.
The matrix identities are the ones used by Gauge.fieldEq_pullback. -/

noncomputable section

open Matrix Set
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Gauge

open ScalarModel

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

private theorem scalarDyad_pullback {u : Four → Four} {φ : Function4} {p : Four}
    (hu : DifferentiableAt ℝ u p) (hφ : DifferentiableAt ℝ φ (u p)) :
    ADM.scalarDyad (φ ∘ u) p =
      (jacobian u p)ᵀ * ADM.scalarDyad φ (u p) * jacobian u p := by
  ext i j
  simp only [ADM.scalarDyad, Matrix.of_apply, d4_chain hφ hu, pullTensor_entry,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The raised Einstein Euler tensor and the scalar Euler expression transform
at a point of an open coordinate patch, including for off-shell fields. -/
theorem fieldEq_tensor_pullback_on {c : Constants} {U V : Set Four} (hU : IsOpen U)
    (hV : IsOpen V) {u : Four → Four} {g : Metric4} {φ : Function4} {p : Four}
    (hp : p ∈ U) (hq : u p ∈ V) (hu : ContDiffOn ℝ 3 u U) (hg : ContDiffOn ℝ 2 g V)
    (hφ : ContDiffOn ℝ 2 φ V) (hs : ∀ z ∈ V, (g z)ᵀ = g z)
    (hJ : IsUnit (jacobian u p).det) (hn : IsUnit (g (u p)).det) :
    fieldEq c (pullMetric u g) (φ ∘ u) p =
      ((jacobian u p)⁻¹ * (fieldEq c g φ (u p)).1 * ((jacobian u p)ᵀ)⁻¹,
        (fieldEq c g φ (u p)).2) := by
  let J := jacobian u p
  have hu' := (hu.contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  have hφ' := (hφ.contDiffAt (hV.mem_nhds hq)).differentiableAt (by norm_num)
  have hEin : ein (pullMetric u g) p = Jᵀ * ein g (u p) * J := by
    unfold ein
    rw [ricci_pullback_on hU hV hp hq hu hg hs hJ hn]
    exact subtract_trace_pull _ _ _ hJ (hs _ hq)
  have hStress : stress (pullMetric u g) (φ ∘ u) p = Jᵀ * stress g φ (u p) * J := by
    change ADM.scalarDyad (φ ∘ u) p - (contract (pullMetric u g p)⁻¹
      (ADM.scalarDyad (φ ∘ u) p) / 2) • pullMetric u g p =
        Jᵀ * (ADM.scalarDyad φ (u p) - (contract (g (u p))⁻¹
          (ADM.scalarDyad φ (u p)) / 2) • g (u p)) * J
    rw [scalarDyad_pullback hu' hφ']
    exact subtract_trace_pull _ _ _ hJ (hs _ hq)
  apply Prod.ext
  · change raise (pullMetric u g p)
      ((-c.gamma⁻¹) • ein (pullMetric u g) p + (2 : ℝ)⁻¹ • stress (pullMetric u g) (φ ∘ u) p) =
      J⁻¹ * raise (g (u p)) ((-c.gamma⁻¹) • ein g (u p) + (2 : ℝ)⁻¹ • stress g φ (u p)) * (Jᵀ)⁻¹
    rw [hEin, hStress]
    have he : Jᵀ * ((-c.gamma⁻¹) • ein g (u p) + (2 : ℝ)⁻¹ • stress g φ (u p)) * J =
        (-c.gamma⁻¹) • (Jᵀ * ein g (u p) * J) + (2 : ℝ)⁻¹ • (Jᵀ * stress g φ (u p) * J) := by
      rw [Matrix.mul_add, Matrix.add_mul]
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    change raise (Jᵀ * g (u p) * J) _ = _
    rw [← he, raise_pull J _ _ hJ]
  · have hentries (i j : Index) : ContDiffOn ℝ 1 (fun z => g z i j) V := by
      intro z hz
      have h := (hg.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).contDiffAt (hV.mem_nhds hz)
      exact ((ADM.contDiffAt_metric_iff.mp h) i j).contDiffWithinAt
    exact box_pullback_on hU hV hp hq (hu.of_le (by norm_num)) hentries hφ hs hJ hn

end QG.Scalar.Geometry.Gauge
