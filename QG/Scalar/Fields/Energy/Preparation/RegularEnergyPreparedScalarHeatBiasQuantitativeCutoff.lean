import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Thickening

/-! Derivative bounds for smooth cutoffs of compact coefficient sets. -/

noncomputable section

open Filter Function MeasureTheory Metric Set ContinuousLinearMap
open scoped ContDiff Convolution Topology

namespace QG.Scalar.Fields

private theorem norm_iteratedFDeriv_convolution_le
    {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {h : E → ℝ} (hh : LocallyIntegrable h volume) (hOne : ∀ y, ‖h y‖ ≤ 1)
    {g : E → V} (hg : HasCompactSupport g) (n : ℕ) (hs : ContDiff ℝ n g) (x : E) :
    ‖iteratedFDeriv ℝ n (h ⋆[lsmul ℝ ℝ, volume] g) x‖ ≤
      ∫ y, ‖iteratedFDeriv ℝ n g y‖ := by
  induction n generalizing V with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    change ‖∫ y, h y • g (x - y)‖ ≤ _
    have hgi : Integrable (fun y => ‖g y‖) :=
      (hs.continuous.integrable_of_hasCompactSupport hg).norm
    have hσ : Integrable (fun y => ‖g (x - y)‖) := by
      exact hgi.comp_sub_left x
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_sub_left_eq_self (fun y => ‖g y‖) volume x]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hσ ?_
    exact Eventually.of_forall fun y => by
      change ‖h y • g (x - y)‖ ≤ ‖g (x - y)‖
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hOne y)
  | succ n ih =>
    have hs₁ : ContDiff ℝ 1 g := hs.of_le (by exact_mod_cast (show 1 ≤ n + 1 by omega))
    have hs' : ContDiff ℝ n (fderiv ℝ g) := hs.fderiv_right (by exact_mod_cast le_rfl)
    have hEq : fderiv ℝ (h ⋆[lsmul ℝ ℝ, volume] g) =
        h ⋆[lsmul ℝ ℝ, volume] fderiv ℝ g := by
      funext y
      exact (hg.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hh hs₁ y).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hEq]
    simpa only [norm_iteratedFDeriv_fderiv] using ih (hg.fderiv ℝ) hs'

section Cutoff

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] [HasContDiffBump E]

private def heatCutoffUnitBump : ContDiffBump (0 : E) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The (L^1) operator norm of the indicated derivative of the fixed
unit-volume bump on the native coefficient space. -/
def regularHeatCutoffKernelPrice (n : ℕ) : ℝ :=
  ∫ x, ‖iteratedFDeriv ℝ n ((heatCutoffUnitBump E).normed volume) x‖

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem regularHeatCutoffKernelPrice_nonneg (n : ℕ) :
    0 ≤ regularHeatCutoffKernelPrice E n := integral_nonneg fun _ => norm_nonneg _

variable {E}

private theorem heatCutoff_scaled_kernel_price {a : ℝ} (ha : 0 < a) (n : ℕ) :
    let b : ContDiffBump (0 : E) := ⟨a / 2, a, half_pos ha, half_lt_self ha⟩
    (∫ x, ‖iteratedFDeriv ℝ n (b.normed volume) x‖) =
      a⁻¹ ^ n * regularHeatCutoffKernelPrice E n := by
  intro b
  let g := (heatCutoffUnitBump E).normed volume
  let d := Module.finrank ℝ E
  have hRaw : (b : E → ℝ) = fun x => (heatCutoffUnitBump E) (a⁻¹ • x) := by
    funext x
    simp only [ContDiffBump.apply, heatCutoffUnitBump, b, sub_zero, smul_smul]
    congr 1 <;> field_simp
  have hScale : b.normed volume = fun x => (a ^ d)⁻¹ • g (a⁻¹ • x) := by
    funext x
    rw [ContDiffBump.normed_def, hRaw, Measure.integral_comp_inv_smul_of_nonneg volume _ ha.le]
    simp only [g, d, ContDiffBump.normed_def, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
    ring
  have hg : ContDiff ℝ n g := (heatCutoffUnitBump E).contDiff_normed
  have hComp : ContDiff ℝ n (fun x : E => g (a⁻¹ • x)) :=
    hg.comp (contDiff_const.smul contDiff_id)
  rw [hScale]
  simp_rw [iteratedFDeriv_const_smul_apply' hComp.contDiffAt,
    iteratedFDeriv_comp_const_smul _ hg, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg ha.le d)),
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr ha.le) n)]
  rw [integral_const_mul, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg
    volume (fun y : E => ‖iteratedFDeriv ℝ n g y‖) ha.le]
  change (a ^ d)⁻¹ * (a⁻¹ ^ n * (a ^ d * regularHeatCutoffKernelPrice E n)) = _
  have hd : (a ^ d) ≠ 0 := pow_ne_zero d ha.ne'
  field_simp

/-- Smooth the indicator of the closed (2a)-neighborhood using a normalized
bump of radius (a). The result equals one on the closed (a)-neighborhood
and is supported in the closed (3a)-neighborhood. Its derivative price
depends on the single scale (a) and the fixed kernel. -/
theorem regularHeatCutoff_quantitative {K : Set E} (hK : IsCompact K) {a : ℝ} (ha : 0 < a) :
    ∃ χ : E → ℝ, (∀ n : ℕ, ContDiff ℝ n χ) ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ cthickening (3 * a) K ∧ EqOn χ 1 (cthickening a K) ∧
      ∀ n x, ‖iteratedFDeriv ℝ n χ x‖ ≤ a⁻¹ ^ n * regularHeatCutoffKernelPrice E n := by
  let b : ContDiffBump (0 : E) := ⟨a / 2, a, half_pos ha, half_lt_self ha⟩
  let A := cthickening (2 * a) K
  let h : E → ℝ := A.indicator 1
  let χ := h ⋆[lsmul ℝ ℝ, volume] b.normed volume
  have hA : IsCompact A := hK.cthickening
  have hh : Integrable h := (integrableOn_const hA.measure_lt_top.ne).integrable_indicator hA.measurableSet
  have hOne (x : E) : ‖h x‖ ≤ 1 := by
    by_cases hx : x ∈ A <;> simp [h, hx]
  have hSupport : tsupport χ ⊆ cthickening (3 * a) K := by
    apply closure_minimal _ isClosed_cthickening
    intro x hx
    by_contra hout
    apply hx
    change (∫ y, h y • b.normed volume (x - y)) = 0
    apply integral_eq_zero_of_ae
    refine .of_forall fun y => ?_
    by_cases hy : y ∈ A
    · have hdist : a ≤ dist (x - y) 0 := by
        by_contra hh'
        have hy' : y ∈ cthickening (2 * a) K := hy
        rw [hK.cthickening_eq_biUnion_closedBall (by positivity)] at hy'
        obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp hy'
        apply hout
        apply (closedBall_subset_cthickening hz (3 * a))
        apply mem_closedBall.mpr
        have hxy : dist x y ≤ a := by
          rw [dist_eq_norm, ← dist_zero_right]
          exact le_of_lt (lt_of_not_ge hh')
        linarith [dist_triangle x y z, mem_closedBall.mp hyz]
      change h y • b.normed volume (x - y) = 0
      rw [ContDiffBump.normed_def, b.zero_of_le_dist hdist, zero_div, smul_zero]
    · simp [h, hy]
  refine ⟨χ, fun n => b.hasCompactSupport_normed.contDiff_convolution_right
    (lsmul ℝ ℝ) hh.locallyIntegrable b.contDiff_normed, ?_, hSupport, ?_, ?_⟩
  · exact hK.cthickening.of_isClosed_subset isClosed_closure hSupport
  · intro x hx
    have hxA : x ∈ A := cthickening_mono (by linarith) K hx
    have hs : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro y
      apply ContinuousLinearMap.ext
      intro z
      change z * y = y * z
      exact mul_comm z y
    change (h ⋆[lsmul ℝ ℝ, volume] b.normed volume) x = 1
    rw [convolution_symm _ hs, ContDiffBump.normed_convolution_eq_right (φ := b)]
    · simp [h, hxA]
    · intro y hy
      have hx' := hx
      rw [hK.cthickening_eq_biUnion_closedBall ha.le] at hx'
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp hx'
      have hyA : y ∈ A := by
        apply closedBall_subset_cthickening hz (2 * a)
        exact mem_closedBall.mpr (by linarith [dist_triangle y x z, mem_ball.mp hy, mem_closedBall.mp hxz])
      simp [h, hyA, hxA]
  · intro n x
    calc
      ‖iteratedFDeriv ℝ n χ x‖ ≤
          ∫ y, ‖iteratedFDeriv ℝ n (b.normed volume) y‖ :=
        norm_iteratedFDeriv_convolution_le hh.locallyIntegrable hOne
          b.hasCompactSupport_normed n b.contDiff_normed x
      _ = a⁻¹ ^ n * regularHeatCutoffKernelPrice E n :=
        heatCutoff_scaled_kernel_price (E := E) ha n

end Cutoff

end QG.Scalar.Fields
