import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxFreeTraces
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

abbrev initialMomentPeriod : ℝ := 2 * Real.pi

private theorem period_pos : 0 < initialMomentPeriod := by
  unfold initialMomentPeriod
  positivity

/-- A smooth window on two periods whose two translates sum to one. -/
def initialPhaseWindow (t : ℝ) : ℝ :=
  Real.smoothTransition (t / initialMomentPeriod) -
    Real.smoothTransition (t / initialMomentPeriod - 1)

private theorem window_smooth : ContDiff ℝ ∞ initialPhaseWindow := by
  unfold initialPhaseWindow
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.div_const _)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.div_const _).sub contDiff_const))

theorem initialPhaseWindow_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : initialPhaseWindow t = 0 := by
  have h₀ : t / initialMomentPeriod ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht period_pos.le
  simp only [initialPhaseWindow, Real.smoothTransition.zero_of_nonpos h₀,
    Real.smoothTransition.zero_of_nonpos (show t / initialMomentPeriod - 1 ≤ 0 by linarith), sub_zero]

theorem initialPhaseWindow_zero_of_ge {t : ℝ} (ht : 2 * initialMomentPeriod ≤ t) :
    initialPhaseWindow t = 0 := by
  have h₂ : 2 ≤ t / initialMomentPeriod := (le_div_iff₀ period_pos).mpr ht
  simp only [initialPhaseWindow, Real.smoothTransition.one_of_one_le (show 1 ≤ t / initialMomentPeriod by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ t / initialMomentPeriod - 1 by linarith), sub_self]

theorem initialPhaseWindow_add_period {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ initialMomentPeriod) :
    initialPhaseWindow t + initialPhaseWindow (t + initialMomentPeriod) = 1 := by
  have h₀ : 0 ≤ t / initialMomentPeriod := div_nonneg ht₀ period_pos.le
  have h₁ : t / initialMomentPeriod ≤ 1 := (div_le_one period_pos).mpr ht₁
  have hPlus : (t + initialMomentPeriod) / initialMomentPeriod = t / initialMomentPeriod + 1 := by
    rw [add_div, div_self period_pos.ne']
  rw [initialPhaseWindow, initialPhaseWindow, hPlus, add_sub_cancel_right,
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h₁),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t / initialMomentPeriod + 1)]
  ring

private theorem window_compact : HasCompactSupport initialPhaseWindow := by
  have hs : Function.support initialPhaseWindow ⊆ Icc 0 (2 * initialMomentPeriod) := by
    intro t ht
    have hn : initialPhaseWindow t ≠ 0 := ht
    exact ⟨le_of_not_ge fun h => hn (initialPhaseWindow_zero_of_nonpos h),
      le_of_not_ge fun h => hn (initialPhaseWindow_zero_of_ge h)⟩
  exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hs isClosed_Icc)

private theorem window_joint_bounded (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ n, ∀ p : ScalarModel.Four,
      ‖iteratedFDeriv ℝ i (initialPhaseWindow ∘ Prod.fst) p‖ ≤ C * ‖ContinuousLinearMap.fst ℝ ℝ Space3‖ ^ i := by
  obtain ⟨C, hC, hbound⟩ := window_compact.exists_bound_iteratedFDeriv window_smooth n
  refine ⟨C, hC, fun i hi p => ?_⟩
  change ‖iteratedFDeriv ℝ i (initialPhaseWindow ∘ ⇑(ContinuousLinearMap.fst ℝ ℝ Space3)) p‖ ≤ _
  rw [(ContinuousLinearMap.fst ℝ ℝ Space3).iteratedFDeriv_comp_right window_smooth p (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hbound i hi p.1) (by positivity)

private theorem cutProfile_decay {f : Periodic} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (h : Rapid f) (m n : ℕ) : ∃ C : ℝ, ∀ p : ScalarModel.Four,
      ‖p‖ ^ m * ‖iteratedFDeriv ℝ n (fun y : ScalarModel.Four => initialPhaseWindow y.1 * f y.1 y.2) p‖ ≤ C := by
  let F := fun y : ScalarModel.Four => initialPhaseWindow y.1 * f y.1 y.2
  let T := 2 * initialMomentPeriod
  let B := ‖ContinuousLinearMap.fst ℝ ℝ Space3‖
  obtain ⟨C, hC, hχ⟩ := window_joint_bounded n
  choose C₀ h₀ using fun j => h 0 j
  choose Cₘ hₘ using fun j => h m j
  let D (i : ℕ) := (n.choose i : ℝ) * (C * B ^ i) * (T ^ m * C₀ (n - i) + Cₘ (n - i))
  have h₀' (j : ℕ) (p : ScalarModel.Four) : ‖iteratedFDeriv ℝ j (Function.uncurry f) p‖ ≤ C₀ j := by
    simpa only [pow_zero, one_mul] using h₀ j p.1 p.2
  have hD (i : ℕ) : 0 ≤ D i := by
    have hCₘ := (by positivity : 0 ≤ ‖(0 : Space3)‖ ^ m *
      ‖iteratedFDeriv ℝ (n - i) (Function.uncurry f) ((0 : ℝ), (0 : Space3))‖).trans
      (hₘ (n - i) 0 0)
    have hC₀ := (norm_nonneg _).trans (h₀' (n - i) 0)
    have hT : 0 ≤ T := mul_nonneg (by norm_num) period_pos.le
    unfold D
    positivity
  refine ⟨∑ i ∈ Finset.range (n + 1), D i, fun p => ?_⟩
  by_cases hp : p.1 ∈ Icc 0 T
  · have hmax : ‖p‖ ^ m ≤ T ^ m + ‖p.2‖ ^ m := by
      have ht : ‖p.1‖ ≤ T := by simpa only [Real.norm_of_nonneg hp.1] using hp.2
      have hT : 0 ≤ T := (norm_nonneg _).trans ht
      rw [Prod.norm_def, max_def]
      split
      · exact le_add_of_nonneg_left (pow_nonneg hT _)
      · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (norm_nonneg _) ht _) (by positivity)
    have hF := norm_iteratedFDeriv_mul_le
      (window_smooth.comp (ContinuousLinearMap.fst ℝ ℝ Space3).contDiff) hf p (n := n) (by simp)
    change ‖p‖ ^ m * ‖iteratedFDeriv ℝ n F p‖ ≤ _
    refine (mul_le_mul_of_nonneg_left hF (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hnorm (i : ℕ) : ‖p‖ ^ m * ‖iteratedFDeriv ℝ i (Function.uncurry f) p‖ ≤
        T ^ m * C₀ i + Cₘ i := by
      refine (mul_le_mul_of_nonneg_right hmax (norm_nonneg _)).trans ?_
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (h₀' i p) (by positivity)) (hₘ i p.1 p.2)
    calc
      _ = ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i
          (initialPhaseWindow ∘ ⇑(ContinuousLinearMap.fst ℝ ℝ Space3)) p‖) *
          (‖p‖ ^ m * ‖iteratedFDeriv ℝ (n - i) (Function.uncurry f) p‖) := by ring
      _ ≤ D i := mul_le_mul
        (mul_le_mul_of_nonneg_left (hχ i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) p) (by positivity))
        (hnorm (n - i)) (by positivity) (by positivity)
  · have hz : F =ᶠ[𝓝 p] 0 := by
      have hnhds : {q : ScalarModel.Four | q.1 ∈ (Icc 0 T)ᶜ} ∈ 𝓝 p :=
        (isClosed_Icc.isOpen_compl.preimage continuous_fst).mem_nhds hp
      filter_upwards [hnhds] with q hq
      change q.1 ∉ Icc 0 T at hq
      by_cases ht : q.1 ≤ 0
      · simp [F, initialPhaseWindow_zero_of_nonpos ht]
      · have hqT : T ≤ q.1 := le_of_not_ge fun hle => hq ⟨le_of_not_ge ht, hle⟩
        simp [F, initialPhaseWindow_zero_of_ge hqT]
    change ‖p‖ ^ m * ‖iteratedFDeriv ℝ n F p‖ ≤ _
    rw [(hz.iteratedFDeriv ℝ n).eq_of_nhds]
    simpa using Finset.sum_nonneg (fun i (_ : i ∈ Finset.range (n + 1)) => hD i)

def initialWindowedProfile {f : Periodic} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (h : Rapid f) : SchwartzMap (WithLp 2 ScalarModel.Four) ℂ :=
  SchwartzMap.postcompCLM Complex.ofRealCLM <|
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space3)
      ⟨_, (window_smooth.comp (ContinuousLinearMap.fst ℝ ℝ Space3).contDiff).mul hf,
        cutProfile_decay hf h⟩

theorem initialWindowedProfile_apply {f : Periodic} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (h : Rapid f) (p : ScalarModel.Four) : initialWindowedProfile hf h (WithLp.toLp 2 p) =
      ((initialPhaseWindow p.1 * f p.1 p.2 : ℝ) : ℂ) := rfl

end QG.Scalar.Geometry.AuxiliaryPrice
