import QG.Scalar.Fields.Peierls.WaitGaugeGradient

/-! The sourced linearized reduced equations imply the homogeneous gauge wave. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff traceAdjust)
open QG.Scalar.Geometry.Gauge (gamma)

def tensorTraceDivergence (g T : Metric4) (p : Four) (k : Index) : ℝ :=
  ∑ b, ∑ j, (g p)⁻¹ b j * (covariantTensorDerivative g T j b k p -
    covariantTensorDerivative g T k b j p / 2)

private theorem symCovectorDerivative_smooth {g U : Metric4} {p : Four}
    (hC : ∀ i, ContDiffAt ℝ 1 (gamma g i) p) (hU : ContDiffAt ℝ 2 U p) (l : Index) :
    ContDiffAt ℝ 1 (symCovectorDerivative g U l) p := by
  have hD (i : Index) : ContDiffAt ℝ 1 (covectorMatrixDerivative (gamma g) U i) p := by
    have ht : ContDiffAt ℝ 1 (fun q => (gamma g i q)ᵀ) p :=
      contDiffAt_metric_iff.mpr fun a b => contDiffAt_metric_iff.mp (hC i) b a
    exact (matrixD_smooth_at hU i).sub (ht.mul (hU.of_le (by norm_num)))
  exact contDiffAt_metric_iff.mpr fun a b =>
    (((contDiffAt_metric_iff.mp (hD a)) b l).add ((contDiffAt_metric_iff.mp (hD b)) a l)).div_const 2

private theorem traceAdjust_loweredSource_smooth {g J : Metric4} {p : Four}
    (hg : ContDiffAt ℝ 1 g p) (hJ : ContDiffAt ℝ 1 J p) (hu : IsUnit (g p).det) :
    ContDiffAt ℝ 1 (fun q => traceAdjust (g q) (loweredSourceTensor g J q)) p := by
  let L := loweredSourceTensor g J
  have hL : ContDiffAt ℝ 1 L p := (hg.mul hJ).mul hg
  have hInv : ContDiffAt ℝ 1 (fun q => (g q)⁻¹) p := by
    obtain ⟨u, h⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hu
    have hi := contDiffAt_ringInverse (𝕜 := ℝ) (n := 1) u
    rw [h] at hi
    simpa only [Matrix.nonsing_inv_eq_ringInverse] using hi.fun_comp p hg
  have hS : ContDiffAt ℝ 1 (fun q => contract (g q)⁻¹ (L q) / 2) p := by
    unfold contract
    exact (ContDiffAt.sum fun b _ => ContDiffAt.sum fun a _ =>
      ((contDiffAt_metric_iff.mp hInv) b a).mul ((contDiffAt_metric_iff.mp hL) b a)).div_const 2
  exact hL.sub (hS.smul hg)

private theorem tensorTraceDivergence_sub_const {g T A B : Metric4} {p : Four}
    (hA : ContDiffAt ℝ 1 A p) (hB : ContDiffAt ℝ 1 B p) (γ : ℝ)
    (he : T =ᶠ[𝓝 p] fun q => A q - γ • B q) (k : Index) :
    tensorTraceDivergence g T p k =
      tensorTraceDivergence g A p k - γ * tensorTraceDivergence g B p k := by
  have hval (i j : Index) : T p i j = A p i j - γ * B p i j := by
    simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun M : Tensor => M i j) he.eq_of_nhds
  have hD (i j k : Index) : d4 (fun q => T q j k) i p =
      d4 (fun q => A q j k) i p - γ * d4 (fun q => B q j k) i p := by
    have h : (fun q => T q j k) =ᶠ[𝓝 p] fun q => A q j k - γ * B q j k := by
      filter_upwards [he] with q hq
      simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using
        congrArg (fun M : Tensor => M j k) hq
    have hAd := ((contDiffAt_metric_iff.mp hA) j k).differentiableAt one_ne_zero
    have hBd := ((contDiffAt_metric_iff.mp hB) j k).differentiableAt one_ne_zero
    unfold d4
    rw [h.fderiv_eq, fderiv_fun_sub hAd (hBd.const_mul γ), fderiv_const_mul hBd]
    rfl
  have hcov (i j k : Index) : covariantTensorDerivative g T i j k p =
      covariantTensorDerivative g A i j k p - γ * covariantTensorDerivative g B i j k p := by
    simp only [covariantTensorDerivative, hD, hval, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.mul_sum, mul_add]
    have h₁ : (∑ r, connection g p r i j * (γ * B p r k)) =
      ∑ r, γ * (connection g p r i j * B p r k) :=
      Finset.sum_congr rfl fun _ _ => by ring
    have h₂ : (∑ r, connection g p r i k * (γ * B p j r)) =
      ∑ r, γ * (connection g p r i k * B p j r) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [h₁,h₂]
    ring
  unfold tensorTraceDivergence
  simp only [hcov]
  have hterm (b j : Index) :
      (covariantTensorDerivative g A j b k p - γ * covariantTensorDerivative g B j b k p) -
        (covariantTensorDerivative g A k b j p - γ * covariantTensorDerivative g B k b j p) / 2 =
        (covariantTensorDerivative g A j b k p - covariantTensorDerivative g A k b j p / 2) -
          γ * (covariantTensorDerivative g B j b k p - covariantTensorDerivative g B k b j p / 2) :=
    by ring
  simp only [hterm]
  have hFactor : (∑ b, ∑ j, (g p)⁻¹ b j * (γ * (covariantTensorDerivative g B j b k p -
      covariantTensorDerivative g B k b j p / 2))) =
      γ * ∑ b, ∑ j, (g p)⁻¹ b j * (covariantTensorDerivative g B j b k p -
        covariantTensorDerivative g B k b j p / 2) := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib] at hFactor ⊢
  rw [hFactor]

/-- Each specified covector column obeys the homogeneous Einstein–scalar gauge wave. -/
theorem covectorGaugeWave_of_reduced {g U T : Metric4} {φ : Function4} {I : Set ℝ} {S : Set Four}
    {J : Source} (hS : IsOpen S) (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hs : ∀ q ∈ S, (g q).IsSymm) (hu : ∀ q ∈ S, IsUnit (g q).det)
    (hJ : CompleteSource g φ I J) {p : Four} (hp : p ∈ S) (hpI : p.1 ∈ I)
    (hU : ContDiffAt ℝ 2 U p) (γ r : ℝ) (k l : Index)
    (hW : tensorTraceDivergence g T p k = -γ / 2 * r * d4 φ k p)
    (hMetric : T =ᶠ[𝓝 p] fun q => symCovectorDerivative g U l q -
      γ • traceAdjust (g q) (loweredSourceTensor g J.1 q))
    (hScalar : r + (∑ a, ∑ b, (g p)⁻¹ a b * U p b l * d4 φ a p) = J.2 p) :
    (∑ b, ∑ j, (g p)⁻¹ b j * covectorMatrixHessian (gamma g) U j b p k l) +
      (∑ a, (∑ b, (g p)⁻¹ a b * ricci g p b k) * U p a l) -
        γ * (∑ a, ∑ b, (g p)⁻¹ a b * U p b l * d4 φ a p) * d4 φ k p = 0 := by
  let A := symCovectorDerivative g U l
  let B := fun q => traceAdjust (g q) (loweredSourceTensor g J.1 q)
  obtain ⟨hg₂, hΓ, _, _, _⟩ := open_metric_connection hS hg hs hu hp
  have hg₁ : ContDiffAt ℝ 1 g p := hg₂.of_le (by norm_num)
  have hA : ContDiffAt ℝ 1 A p :=
    symCovectorDerivative_smooth (fun i => (hΓ i).of_le (by norm_num)) hU l
  have hB : ContDiffAt ℝ 1 B p := traceAdjust_loweredSource_smooth hg₁ ((hJ.1.2.1 1).contDiffAt) (hu p hp)
  have hSource : tensorTraceDivergence g B p k = J.2 p / 2 * d4 φ k p :=
    completeSource_traceAdjust_divergence hJ hpI hg₁
      (Filter.mem_of_superset (hS.mem_nhds hp) (fun q hq => hs q hq)) (hu p hp) k
  have hBalance := tensorTraceDivergence_sub_const (g := g) hA hB γ hMetric k
  rw [hW, hSource, ← hScalar] at hBalance
  have hWave := symCovectorDerivative_traceDivergence hS hg hs hu hp hU k l
  change 2 * tensorTraceDivergence g A p k =
    (∑ b, ∑ j, (g p)⁻¹ b j * covectorMatrixHessian (gamma g) U j b p k l) +
      ∑ a, (∑ b, (g p)⁻¹ a b * ricci g p b k) * U p a l at hWave
  rw [← hWave]
  linear_combination -2 * hBalance

end QG.Scalar.Fields
