import QG.Scalar.Scattering.Shifts.HardShiftReverseTimed
import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
import QG.Scalar.Scattering.Delay.DelayQuarticFree
import Mathlib.Analysis.Normed.Group.Tannery

/-! Strong free convergence of the adjoint of the full gated raising operator. -/

noncomputable section
open Filter MeasureTheory ContinuousLinearMap
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private hardShift_shiftIntegral_reverse_timed_bound from QG.Scalar.Scattering.Shifts.HardShiftReverseTimed
open private gatedShiftBlock gatedShiftPrice gatedShiftPrice_summable gatedShiftPrice_nonneg
  gatedShiftBlock_bound hardShiftGatedRaising_series
  from QG.Scalar.Scattering.Shifts.HardShiftGatedOperator
open private lowerClock_gate_contract from QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator
open private delay_free_adjoint from QG.Scalar.Scattering.Delay.DelayQuarticFree

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem gatedShift_block_reverse_dual_limit (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (n : ℕ) (u : x.H.E) :
    ∃ C : ℝ → ℝ, (∀ t, 0 ≤ C t) ∧ Tendsto C (cocompact ℝ) (𝓝 0) ∧
      ∀ t v, ‖gatedShiftBlock hB hsmall n (x.F.free t v) (x.F.free t u)‖ ≤ C t * ‖v‖ := by
  let P := LowerClock.cut x B (n+3)
  have hm (a : Spins n) := hardShift_shiftIntegral_reverse_timed_bound hB hsmall n (P u) a
  choose m hm₀ hm₁ hm₂ using hm
  let C₀ := RadialForms.coefficient 2 3 n
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀,RadialForms.coefficient]; positivity
  refine ⟨fun t => C₀ * ∑ a : Spins n, m a t,
    fun t => mul_nonneg hC₀ (Finset.sum_nonneg fun a _ => hm₀ a t), ?_, ?_⟩
  · simpa only [Finset.sum_const_zero, mul_zero] using
      tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ (fun a _ => hm₁ a))
  intro t v
  have hP : ‖P v‖ ≤ ‖v‖ := by
    unfold P
    rw [LowerClock.cut_apply_eq_gate]
    exact (lowerClock_gate_contract B _).trans
      ((Recognition.fromSpectral x.F.number).toEvents.contract measurableSet_Iic _)
  unfold gatedShiftBlock RadialForms.lifted
  rw [lowerClock_cut_free, lowerClock_cut_free, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC₀]
  calc
    _ ≤ C₀ * ∑ a : Spins n, ‖∫ k, LowerClock.shiftPair (hardShiftData c hB hsmall)
        (spectator x (x.F.free t (P v)) k a) (spectator x (x.F.free t (P u)) k a)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) hC₀
    _ ≤ C₀ * ∑ a : Spins n, m a t * ‖v‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
        (hm₂ a t (P v)).trans (mul_le_mul_of_nonneg_left hP (hm₀ a t))) hC₀
    _ = _ := by simp only [Finset.sum_mul, mul_assoc]

theorem hardShiftGatedRaising_adjoint_freeConjugate_tendsto (hB : 0 < B) (hsmall : B ≤ c.mass/2)
    (u : x.H.E) :
    Tendsto (fun t : ℝ => delayFreeConjugate x (hardShiftGatedRaising hB hsmall).adjoint t u)
      (cocompact ℝ) (𝓝 0) := by
  choose C hC₀ hC hCe using fun n => gatedShift_block_reverse_dual_limit hB hsmall n u
  let M (n : ℕ) := gatedShiftPrice c B n * ‖u‖
  let N (t : ℝ) (n : ℕ) := min (M n) (C n t)
  have hN (t n) : 0 ≤ N t n := le_min (mul_nonneg (gatedShiftPrice_nonneg n) (norm_nonneg _)) (hC₀ n t)
  have hM : Summable M := (gatedShiftPrice_summable hB).mul_right _
  have hS : Tendsto (fun t => ∑' n, N t n) (cocompact ℝ) (𝓝 0) := by
    have hzero (n : ℕ) : Tendsto (fun t => N t n) (cocompact ℝ) (𝓝 0) :=
      squeeze_zero (fun t => hN t n) (fun _ => min_le_right _ _) (hC n)
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hM hzero
      (Eventually.of_forall fun t n => by rw [Real.norm_of_nonneg (hN t n)]; exact min_le_left _ _)
  let V (t : ℝ) := delayFreeConjugate x (hardShiftGatedRaising hB hsmall).adjoint t u
  have hinner (t : ℝ) (v : x.H.E) : ‖⟪V t,v⟫_ℂ‖ ≤ (∑' n, N t n) * ‖v‖ := by
    have hNs : Summable (N t) := hM.of_nonneg_of_le (hN t) (fun _ => min_le_left _ _)
    have hb (n : ℕ) :
        ‖gatedShiftBlock hB hsmall n (x.F.free t v) (x.F.free t u)‖ ≤ N t n * ‖v‖ := by
      have h := gatedShiftBlock_bound hB hsmall n (x.F.free t v) (x.F.free t u)
      rw [free_norm, free_norm] at h
      rw [show gatedShiftPrice c B n * ‖v‖ * ‖u‖ = (gatedShiftPrice c B n * ‖u‖) * ‖v‖ by ring] at h
      rcases le_total (M n) (C n t) with hc | hc
      · rwa [show N t n = M n from min_eq_left hc]
      · rw [show N t n = C n t from min_eq_right hc]
        exact hCe n t v
    have hm := hNs.mul_right ‖v‖
    have hs := hm.of_nonneg_of_le (fun _ => norm_nonneg _) hb
    simp only [V, delayFreeConjugate_apply, ← delay_free_adjoint t, adjoint_inner_left, hardShiftGatedRaising_series]
    exact (norm_tsum_le_tsum_norm hs).trans ((hs.tsum_le_tsum hb hm).trans_eq tsum_mul_right)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hS
  intro t
  change ‖V t‖ ≤ _
  by_cases h : V t = 0
  · simp only [h,norm_zero]
    exact tsum_nonneg (hN t)
  · have he := hinner t (V t)
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two] at he
    exact le_of_mul_le_mul_right he (norm_pos_iff.mpr h)

end QG.Scalar.Scattering
