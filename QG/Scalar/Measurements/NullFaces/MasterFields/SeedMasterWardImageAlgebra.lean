import QG.Scalar.Fields.Peierls.WaitGaugePropagation

/-! Recovering the raised source Ward equation from the contracted linearized Bianchi identity. -/

noncomputable section

open Filter Matrix QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Fields
open QG.Scalar.Geometry.ADM (traceAdjust)
open QG.Scalar.Geometry.Gauge (gamma_apply matrixD_apply)
open private traceAdjust_loweredSource_smooth tensorTraceDivergence_sub_const
  from QG.Scalar.Fields.Peierls.WaitGaugePropagation
open private traceAdjust_gradient_contraction from QG.Scalar.Fields.Slices.WaitSourceTrace

set_option autoImplicit false
set_option maxHeartbeats 1300000

private theorem raisedWard_of_lowered {g : Metric4} {φ : Function4} {J : Source} {p : Four}
    (hg : ContDiffAt ℝ 1 g p) (hJ : ContDiffAt ℝ 1 J.1 p)
    (hgs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hu : IsUnit (g p).det)
    (hL : ∀ k, (∑ b, ∑ j, (g p)⁻¹ b j *
      covariantTensorDerivative g (loweredSourceTensor g J.1) j b k p) =
        J.2 p / 2 * d4 φ k p) (a : Index) :
    2 * (∑ i, (d4 (fun q => J.1 q i a) i p + ∑ r,
      (connection g p i i r * J.1 p r a + connection g p a i r * J.1 p i r))) =
      J.2 p * ∑ i, (g p)⁻¹ a i * d4 φ i p := by
  let G := (g p)⁻¹
  let B (j : Index) := raisedTensorDerivativeMatrix g J.1 j p
  let W : Form4 := fun a => ∑ j, B j j a
  have hG : G.IsSymm := by
    change ((g p)⁻¹)ᵀ = (g p)⁻¹
    rw [Matrix.transpose_nonsing_inv, hgs.self_of_nhds.eq]
  have hD (j k : Index) : (∑ b, G b j *
      covariantTensorDerivative g (loweredSourceTensor g J.1) j b k p) =
        ∑ a, B j j a * g p a k := by
    simp only [← covariantTensorDerivativeMatrix_entry, loweredTensorDerivative hg hJ hgs hu]
    change (∑ b, G b j * (g p * B j * g p) b k) = _
    conv_lhs =>
      enter [2, b]
      rw [hG.apply j b]
    change (G * (g p * B j * g p)) j k = _
    rw [← Matrix.mul_assoc G (g p * B j) (g p), ← Matrix.mul_assoc G (g p) (B j),
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.mul_apply]
  have hW (k : Index) : (W ᵥ* g p) k = J.2 p / 2 * d4 φ k p := by
    calc
      (W ᵥ* g p) k = ∑ j, ∑ b, G b j *
          covariantTensorDerivative g (loweredSourceTensor g J.1) j b k p := by
        simp only [hD, W, Matrix.vecMul, dotProduct, Finset.sum_mul]
        exact Finset.sum_comm
      _ = _ := (Finset.sum_comm.trans (hL k))
  have hscale : (2 : ℝ) • (W ᵥ* g p) = J.2 p • (fun k => d4 φ k p) := by
    funext k
    change 2 * (W ᵥ* g p) k = J.2 p * d4 φ k p
    rw [hW]
    ring
  have hRaised := congrArg (fun w : Form4 => w ᵥ* G) hscale
  change ((2 : ℝ) • (W ᵥ* g p)) ᵥ* G =
    (J.2 p • (fun k => d4 φ k p)) ᵥ* G at hRaised
  rw [Matrix.smul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu,
    Matrix.vecMul_one, Matrix.smul_vecMul] at hRaised
  have hLeft : W a = ∑ i, (d4 (fun q => J.1 q i a) i p + ∑ r,
      (connection g p i i r * J.1 p r a + connection g p a i r * J.1 p i r)) := by
    simp only [W, B, raisedTensorDerivativeMatrix, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply, matrixD_apply, gamma_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    exact Finset.sum_congr rfl fun r _ => by rw [mul_comm (J.1 p i r)]
  have hRight : ((fun k => d4 φ k p) ᵥ* G) a =
      ∑ i, G a i * d4 φ i p := by
    change (∑ i, d4 φ i p * G i a) = _
    exact Finset.sum_congr rfl fun i _ => by rw [hG.apply a i, mul_comm]
  have hEntry := congrFun hRaised a
  change 2 * W a = J.2 p * ((fun k => d4 φ k p) ᵥ* G) a at hEntry
  rw [hLeft, hRight] at hEntry
  exact hEntry

/-- The raised Ward row, recovered without assuming source conservation. -/
theorem seedMaster_ward_of_bianchi {g T : Metric4} {φ : Function4} {J : Source} {p : Four}
    (hg : ContDiffAt ℝ 1 g p) (hJ : ContDiffAt ℝ 1 J.1 p)
    (hgs : ∀ᶠ q in 𝓝 p, (g q).IsSymm) (hu : IsUnit (g p).det) {γ : ℝ} (hγ : γ ≠ 0)
    (he : T =ᶠ[𝓝 p] fun q => (-γ) • traceAdjust (g q) (loweredSourceTensor g J.1 q))
    (hW : ∀ k, tensorTraceDivergence g T p k = -γ / 2 * J.2 p * d4 φ k p) (a : Index) :
    2 * (∑ i, (d4 (fun q => J.1 q i a) i p + ∑ r,
      (connection g p i i r * J.1 p r a + connection g p a i r * J.1 p i r))) =
      J.2 p * ∑ i, (g p)⁻¹ a i * d4 φ i p := by
  let L := loweredSourceTensor g J.1
  let B := fun q => traceAdjust (g q) (L q)
  have hB : ContDiffAt ℝ 1 B p := traceAdjust_loweredSource_smooth hg hJ hu
  have hE : T =ᶠ[𝓝 p] fun q => (0 : Metric4) q - γ • B q := by
    simpa only [Pi.zero_apply, zero_sub, neg_smul] using he
  refine raisedWard_of_lowered hg hJ hgs hu (fun k => ?_) a
  have htrace := tensorTraceDivergence_sub_const (g := g) (A := (0 : Metric4)) contDiffAt_const hB γ hE k
  have hzero : tensorTraceDivergence g 0 p k = 0 := by
    simp [tensorTraceDivergence, covariantTensorDerivative, d4]
  rw [hW, hzero, zero_sub] at htrace
  have hc : tensorTraceDivergence g B p k = J.2 p / 2 * d4 φ k p := by
    apply mul_left_cancel₀ hγ
    linear_combination htrace
  have hL : ContDiffAt ℝ 1 L p := (hg.mul hJ).mul hg
  have hD (i b j : Index) : covariantTensorDerivative g B i b j p =
      traceAdjust (g p) (covariantTensorDerivativeMatrix g L i p) b j := by
    rw [← covariantTensorDerivativeMatrix_entry]
    exact congrArg (fun M : Tensor => M b j) (traceAdjust_covariantTensorDerivative hg hL hu hgs i)
  simp only [tensorTraceDivergence, hD] at hc
  rw [traceAdjust_gradient_contraction hgs.self_of_nhds hu] at hc
  simpa only [covariantTensorDerivativeMatrix_entry] using hc

end QG.Scalar.Measurements.Stations
