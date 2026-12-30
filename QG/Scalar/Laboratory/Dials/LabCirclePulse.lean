import QG.Scalar.Laboratory.Dials.LabCirclePeriodic
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-! A tunable momentum clip and a normalized starting pulse. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology
namespace QG.Scalar.Laboratory

open ScalarModel.Lab

def labMomentumClip (B u : ℝ) : ℝ :=
  u * Real.smoothTransition ((4 - (u/B)^2) / 3)

theorem labMomentumClip_smooth (B : ℝ) (n : ℕ∞) :
    ContDiff ℝ n (labMomentumClip B) := by
  apply contDiff_id.mul
  apply Real.smoothTransition.contDiff.comp
  fun_prop

theorem labMomentumClip_eq {B : ℝ} (hB : 0 < B) {u : ℝ} (hu : |u| ≤ B) :
    labMomentumClip B u = u := by
  have h : |u / B| ≤ 1 := by
    rw [abs_div, abs_of_pos hB, div_le_iff₀ hB, one_mul]
    exact hu
  have hsq : (u/B)^2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (u/B)]
  rw [labMomentumClip, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem labMomentumClip_zero {B : ℝ} (hB : 0 < B) {u : ℝ} (hu : 2 * B ≤ |u|) :
    labMomentumClip B u = 0 := by
  have h : 2 ≤ |u / B| := by rwa [abs_div, abs_of_pos hB, le_div_iff₀ hB]
  have hsq : 4 ≤ (u/B)^2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (u/B)]
  rw [labMomentumClip, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem labMomentumClip_valid {B : ℝ} (hB : 0 < B) : clip (labMomentumClip B) := by
  refine ⟨?_, ?_, fun n => labMomentumClip_smooth B n, B, hB, fun _ => labMomentumClip_eq hB⟩
  · intro u
    simp only [labMomentumClip, neg_div, even_two.neg_pow, neg_mul]
  · apply HasCompactSupport.intro' (isCompact_Icc (a := -(2*B)) (b := 2*B)) isClosed_Icc
    intro u hu
    apply labMomentumClip_zero hB
    exact le_of_lt (lt_of_not_ge fun h => hu (abs_le.mp h))

theorem exists_labClockPulse {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ ψ : ℝ → ℂ, (∀ n : ℕ, ContDiff ℝ n ψ) ∧
      tsupport ψ ⊆ Ioo (-1-Δ) (-1+Δ) ∧ (∫ u, ‖ψ u‖ ^ 2) = 1 := by
  let f : ContDiffBump (-1 : ℝ) := ⟨Δ / 4, Δ / 2, by positivity, by linarith⟩
  let m := ∫ u, f u ^ 2
  have hzero : f (-1) = 1 := f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)
  have hfi : Integrable (fun u => f u ^ 2) := by
    simp only [pow_two]
    exact (f.continuous.mul f.continuous).integrable_of_hasCompactSupport f.hasCompactSupport.mul_left
  have hm : 0 < m := integral_pos_of_integrable_nonneg_nonzero (f.continuous.pow 2) hfi
    (fun _ => sq_nonneg _) (by rw [hzero, one_pow]; exact one_ne_zero)
  let k := (Real.sqrt m)⁻¹
  let ψ (u : ℝ) : ℂ := (k * f u : ℝ)
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro n
    exact Complex.ofRealCLM.contDiff.comp (contDiff_const.mul f.contDiff)
  · have hs : Function.support ψ ⊆ Function.support f := by
      intro u hu
      by_contra! hf
      exact hu (by simp [ψ, Function.notMem_support.mp hf])
    apply (closure_mono hs).trans
    rw [show closure (Function.support (⇑f)) = tsupport (⇑f) from rfl, f.tsupport_eq]
    intro u hu
    have ha : |u - (-1)| ≤ Δ/2 := by simpa only [Metric.mem_closedBall, Real.dist_eq] using hu
    exact ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp ha).2]⟩
  · change (∫ u, ‖(Complex.ofReal (k * f u))‖ ^ 2) = 1
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, integral_const_mul]
    change k^2 * m = 1
    have hr := Real.sq_sqrt hm.le
    simp only [k, inv_pow, hr, inv_mul_cancel₀ hm.ne']

end QG.Scalar.Laboratory
