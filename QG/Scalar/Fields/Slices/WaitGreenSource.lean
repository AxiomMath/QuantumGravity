import QG.Scalar.Fields.Slices.WaitSourceWard
import QG.Scalar.Fields.Peierls.WaitLoweredSource

/-! The compact force for the diagonal-principal Einstein–scalar system. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (traceAdjust)

/-- The metric force after lowering, trace reversal and division by the
Ricci principal coefficient. The scalar force is the original scalar source. -/
def reducedWaitMetricForce (c : Constants) (g : Metric4) (J : Source) (p : Four) : Tensor :=
  (2 * c.gamma) • traceAdjust (g p) (loweredSourceTensor g J.1 p)

theorem reducedWaitMetricForce_symm (c : Constants) (g : Metric4) (J : Source)
    (p : Four) (hg : (g p).IsSymm) (hJ : (J.1 p).IsSymm) :
    (reducedWaitMetricForce c g J p).IsSymm := by
  unfold reducedWaitMetricForce traceAdjust loweredSourceTensor Matrix.IsSymm
  rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_mul, Matrix.transpose_mul, hg, hJ, Matrix.mul_assoc]

theorem reducedWaitMetricForce_zero_off (c : Constants) (g : Metric4) {J : Source}
    {p : Four} (hp : p ∉ locus J) : reducedWaitMetricForce c g J p = 0 := by
  simp [reducedWaitMetricForce, traceAdjust, loweredSourceTensor, (source_off_locus hp).1, contract]

/-- The source in the reduced Ricci equation, before division by its
principal coefficient. -/
def reducedWaitRicciSource (c : Constants) (g : Metric4) (J : Source) (p : Four) : Tensor :=
  (-c.gamma) • traceAdjust (g p) (loweredSourceTensor g J.1 p)

theorem reducedWaitRicciSource_eq (c : Constants) (g : Metric4) (J : Source) (p : Four) :
    reducedWaitRicciSource c g J p = (-1 / 2 : ℝ) • reducedWaitMetricForce c g J p := by
  rw [reducedWaitRicciSource, reducedWaitMetricForce, smul_smul]
  congr 1
  ring

theorem reducedWaitRicciSource_zero_off (c : Constants) (g : Metric4) {J : Source}
    {p : Four} (hp : p ∉ locus J) : reducedWaitRicciSource c g J p = 0 := by
  rw [reducedWaitRicciSource_eq, reducedWaitMetricForce_zero_off c g hp, smul_zero]

theorem completeSource_locus_compact {g : Metric4} {φ : Function4} {I : Set ℝ} {J : Source}
    (h : CompleteSource g φ I J) : IsCompact (locus J) :=
  h.1.1.union h.2.1

theorem completeSource_scalar_smooth {g : Metric4} {φ : Function4} {I : Set ℝ} {J : Source}
    (h : CompleteSource g φ I J) : ContDiff ℝ ∞ J.2 :=
  contDiff_infty.mpr h.2.2.1

/-- The normalized metric force is smooth and compactly supported in the
original complete source carrier for a globally smooth nonsingular metric. -/
theorem reducedWaitMetricForce_smooth_compact {c : Constants} {g : Metric4} {φ : Function4}
    {I : Set ℝ} {J : Source} (hJ : CompleteSource g φ I J)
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
theorem reducedWaitRicciSource_smooth_compact {c : Constants} {g : Metric4} {φ : Function4}
    {I : Set ℝ} {J : Source} (hJ : CompleteSource g φ I J)
    (hg : ∀ i j, ContDiff ℝ ∞ (fun p => g p i j)) (hdet : ∀ p, (g p).det ≠ 0)
    (i j : Index) :
    ContDiff ℝ ∞ (fun p => reducedWaitRicciSource c g J p i j) ∧
      HasCompactSupport (fun p => reducedWaitRicciSource c g J p i j) := by
  obtain ⟨hs,hK⟩ := reducedWaitMetricForce_smooth_compact (c := c) hJ hg hdet i j
  simp_rw [reducedWaitRicciSource_eq, Matrix.smul_apply, smul_eq_mul]
  exact ⟨contDiff_const.mul hs, hK.mul_left⟩

end QG.Scalar.Fields
