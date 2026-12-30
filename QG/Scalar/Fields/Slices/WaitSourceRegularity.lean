import QG.Scalar.Fields.Slices.WaitGreenSource

noncomputable section
open Filter Matrix Set
open scoped ContDiff Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Fields
open ScalarModel
open QG.Scalar.Geometry.ADM (traceAdjust)

/-- The normalized metric force is smooth and compactly supported in the
original complete source carrier for a globally smooth nonsingular metric. -/
theorem reducedWaitMetricForce_smooth_compact_on_extension {c : Constants} {g g₀ : Metric4} {φ : Function4}
    {I : Set ℝ} {J : Source} (hJ : CompleteSource g₀ φ I J)
    (hg : ∀ i j, ContDiff ℝ ∞ (fun p => g p i j)) (hdet : ∀ p, (g p).det ≠ 0)
    (i j : Index) :
    ContDiff ℝ ∞ (fun p => reducedWaitMetricForce c g J p i j) ∧
      HasCompactSupport (fun p => reducedWaitMetricForce c g J p i j) := by
  have hm : ContDiff ℝ ∞ J.1 := contDiff_infty.mpr hJ.1.2.1
  have hm₁ (i j : Index) : ContDiff ℝ ∞ (fun p => J.1 p i j) :=
    contDiff_iff_contDiffAt.mpr fun p =>
      (QG.Scalar.Geometry.ADM.contDiffAt_metric_iff.mp (hm.contDiffAt (x := p))) i j
  have hL (i j : Index) : ContDiff ℝ ∞ (fun p => loweredSourceTensor g J.1 p i j) := by
    unfold loweredSourceTensor
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun b _ => (ContDiff.sum fun a _ => (hg i a).mul (hm₁ a b)).mul (hg b j)
  have hInv (i j : Index) : ContDiff ℝ ∞ (fun p => (g p)⁻¹ i j) :=
    contDiffOn_univ.mp (inv_contDiffOn_entries (fun a b => (hg a b).contDiffOn) (fun p _ => hdet p) i j)
  have htr : ContDiff ℝ ∞ (fun p => contract (g p)⁻¹ (loweredSourceTensor g J.1 p) / 2) :=
    (ContDiff.sum fun a _ => ContDiff.sum fun b _ => (hInv a b).mul (hL a b)).div_const 2
  have hS : ContDiff ℝ ∞ (fun p => reducedWaitMetricForce c g J p i j) := by
    simp only [reducedWaitMetricForce, traceAdjust, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    exact contDiff_const.mul ((hL i j).sub (htr.mul (hg i j)))
  exact ⟨hS, HasCompactSupport.intro (completeSource_locus_compact hJ) fun p hp =>
    congrArg (fun B : Tensor => B i j) (reducedWaitMetricForce_zero_off c g hp)⟩

/-- The Ricci source has the exact compact support and smoothness needed
by the framed reduced solve. -/
theorem reducedWaitRicciSource_smooth_compact_on_extension {c : Constants} {g g₀ : Metric4} {φ : Function4}
    {I : Set ℝ} {J : Source} (hJ : CompleteSource g₀ φ I J)
    (hg : ∀ i j, ContDiff ℝ ∞ (fun p => g p i j)) (hdet : ∀ p, (g p).det ≠ 0)
    (i j : Index) :
    ContDiff ℝ ∞ (fun p => reducedWaitRicciSource c g J p i j) ∧
      HasCompactSupport (fun p => reducedWaitRicciSource c g J p i j) := by
  obtain ⟨hs,hK⟩ := reducedWaitMetricForce_smooth_compact_on_extension (c := c) hJ hg hdet i j
  simp_rw [reducedWaitRicciSource_eq, Matrix.smul_apply, smul_eq_mul]
  exact ⟨contDiff_const.mul hs, hK.mul_left⟩

end QG.Scalar.Fields
