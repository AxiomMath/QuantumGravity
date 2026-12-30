import QG.Scalar.Measurements.Survey.Rim.PilotRimShellSupport
import QG.Scalar.Geometry.Dirichlet.PerturbSpatial

/-! The integrated crossed TT gradient has a uniform order-zero bound. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry MeasureTheory Set Filter
open scoped ENNReal

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private theorem rimShell_weightedL2_pair {K : Set Space3} (hK : MeasurableSet K)
    {w f g : Function3} {C : ℝ} (hC : 0 ≤ C) (hw : Continuous w)
    (hW : ∀ x ∈ K, ‖w x‖ ≤ C) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (hOff : ∀ x ∉ K, f x = 0) :
    Integrable (fun x => w x * f x * g x) ∧
      |∫ x, w x * f x * g x| ≤ C * lpNorm f 2 volume * lpNorm g 2 volume := by
  let v := K.indicator w
  have hb (x : Space3) : ‖v x‖ ≤ C := by
    by_cases hx : x ∈ K
    · simpa only [v, indicator_of_mem hx] using hW x hx
    · simpa only [v, indicator_of_notMem hx, norm_zero] using hC
  have hV : MemLp v ∞ volume :=
    memLp_top_of_bound (hw.aestronglyMeasurable.indicator hK) C (.of_forall hb)
  have hVBound : lpNorm v ∞ volume ≤ C := by
    rw [← toReal_eLpNorm, eLpNorm_exponent_top hV.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (eLpNormEssSup_le_of_ae_bound (.of_forall hb))).trans_eq (ENNReal.toReal_ofReal hC)
  have he : v*f*g = fun x => w x * f x * g x := by
    funext x
    by_cases hx : x ∈ K
    · simp only [Pi.mul_apply, v, indicator_of_mem hx]
    · simp only [Pi.mul_apply, hOff x hx, mul_zero, zero_mul]
  have h := spatial_holder_grad_grad hV hf hg
  rw [he] at h
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hVBound lpNorm_nonneg) lpNorm_nonneg)⟩

/-- A differentiated auxiliary slot is paid directly in the Dirichlet norm. -/
theorem rimShell_support_derivativeTest {K : Set Space3} (hK : MeasurableSet K)
    {w g : Function3} {M : ℝ} (hM : 0 ≤ M) (hw : Continuous w)
    (hW : ∀ x ∈ K, ‖w x‖ ≤ M) (hg : MemLp g 2 volume) (hOff : ∀ x ∉ K, g x = 0)
    {a : Aux} (ha : QG.ScalarModel.variation a) {f : Function3} (hf : f ∈ auxFields a) (j : Axis) :
    Integrable (fun x => w x * g x * partialD f j x) ∧
      |∫ x, w x * g x * partialD f j x| ≤ M * lpNorm g 2 volume * dirichlet a := by
  have hD := compact_partialD_memLp ((ha f hf).2 1) (ha f hf).1 2 j
  have h := rimShell_weightedL2_pair hK hM hw hW hg hD hOff
  exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_left (auxField_partialD_le_dirichlet ha hf j)
    (mul_nonneg hM lpNorm_nonneg))⟩

/-- Two integrations by parts remove both derivatives of the TT test.
Only the second spatial derivatives of the weight on the support are used. -/
theorem rimShell_tt_weightedCross_bound (q : TT) {K : Set Space3}
    (hK : IsCompact K) (hq : ∀ i j, tsupport (q.val i j : Function3) ⊆ K)
    {w : Function3} (hw : ContDiff ℝ 3 w) {C : ℝ} (hC : 0 ≤ C)
    (hW : ∀ j k x, x ∈ K → ‖partialD (partialD w j) k x‖ ≤ C) :
    |∫ x, w x * tensorCrossGradient q x| ≤
      C * (∑ i, ∑ j, lpNorm (q.val i j : Function3) 2 volume)^2 := by
  let L (i j : Axis) := lpNorm (q.val i j : Function3) 2 volume
  let G (i j k : Axis) (x : Space3) := partialD (partialD w j) k x * q.val i k x * q.val i j x
  have hG (i j k : Axis) : Integrable (G i j k) ∧
      |∫ x, G i j k x| ≤ C * L i k * L i j := by
    have hCont : Continuous (partialD (partialD w j) k) :=
      (partialD_smooth (m := 0) (partialD_smooth (m := 1) (hw.of_le (by norm_num)) j) k).continuous
    exact rimShell_weightedL2_pair hK.measurableSet hC hCont (hW j k) ((q.val i k).memLp 2)
      ((q.val i j).memLp 2) (fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun h => hx (hq i k h)))
  have hqc (i j : Axis) : HasCompactSupport (q.val i j : Function3) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hq i j)
  rw [rimShell_tt_weightedCross q hqc hw]
  change |∫ x, ∑ i, ∑ j, ∑ k, G i j k x| ≤ _
  rw [integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => (hG i j k).1)))]
  simp_rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => (hG _ j k).1)),
    integral_finsetSum _ (fun k _ => (hG _ _ k).1)]
  calc
    _ ≤ ∑ i, ∑ j, ∑ k, C * L i k * L i j := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => (hG i j k).2)
    _ = C * ∑ i, (∑ j, L i j)^2 := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, pow_two, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun k _ =>
          show 0 ≤ L j k from lpNorm_nonneg)) (Finset.mem_univ i))
        (Finset.sum_nonneg fun k _ => show 0 ≤ L i k from lpNorm_nonneg)


end QG.Scalar.Geometry.Dirichlet
