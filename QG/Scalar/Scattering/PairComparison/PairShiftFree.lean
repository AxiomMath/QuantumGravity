import QG.Scalar.Scattering.PairComparison.PairShiftBlock
import QG.Scalar.Scattering.Shifts.HardShiftSpectatorTimedBound

/-! Free decay of a represented pair shift at fixed spectator occupation. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical
open Canonical.LowerClock (cut)

open private hardShift_shiftIntegral_timed_bound from QG.Scalar.Scattering.Shifts.HardShiftSpectatorTimedBound
open private hardShift_shiftIntegral_reverse_timed_bound from QG.Scalar.Scattering.Shifts.HardShiftReverseTimed
open private lowerClock_gate_contract from QG.Scalar.Scattering.LowerClock.LowerClockGatedOperator
open private delay_free_adjoint from QG.Scalar.Scattering.Delay.DelayQuarticFree

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {B : ℝ}

private theorem pairShiftFree_of_spin_bounds {n : ℕ} {Z : ℝ → x.H.E} {C : ℝ} (hC : 0 ≤ C)
    {m : Spins n → ℝ → ℝ} (hm₀ : ∀ b t, 0 ≤ m b t) (hm : ∀ b, Tendsto (m b) (cocompact ℝ) (𝓝 0))
    (hZ : ∀ t, ‖⟪Z t, Z t⟫_ℂ‖ ≤ C * ∑ b : Spins n, m b t * ‖Z t‖) :
    Tendsto Z (cocompact ℝ) (𝓝 0) := by
  let M (t : ℝ) := C * ∑ b : Spins n, m b t
  have hM : Tendsto M (cocompact ℝ) (𝓝 0) := by
    simpa only [M, Finset.sum_const_zero, mul_zero] using
      tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ (fun b _ => hm b))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ hM
  intro t
  by_cases ht : Z t = 0
  · rw [ht, norm_zero]
    exact mul_nonneg hC (Finset.sum_nonneg fun b _ => hm₀ b t)
  · have h := hZ t
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, pow_two,
      ← Finset.sum_mul, ← mul_assoc] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr ht)

/-- A contractive selector commuting with free evolution preserves strong
free decay of the fixed-occupation shift and its adjoint. -/
theorem pairShiftBlock_free (hB : 0 < B) (hb : B ≤ c.mass/2)
    (Q : ∀ n, Spins n → Op x.H) (hn : ∀ n b, ‖Q n b‖ ≤ 1)
    (hf : ∀ n b t v, Q n b (x.F.free t v) = x.F.free t (Q n b v))
    (n : ℕ) (R : Op x.H) (he : ∀ u v, ⟪v, R u⟫_ℂ = pairShiftBlock hB hb Q n u v)
    (u : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x R t u) (cocompact ℝ) (𝓝 0) ∧
      Tendsto (fun t => delayFreeConjugate x R.adjoint t u) (cocompact ℝ) (𝓝 0) := by
  let P := cut x B (n+3)
  let C := RadialForms.coefficient 2 3 n
  have hC : 0 ≤ C := by dsimp [C, RadialForms.coefficient]; positivity
  have hP (v : x.H.E) : ‖P v‖ ≤ ‖v‖ := by
    unfold P
    rw [LowerClock.cut_apply_eq_gate]
    exact (lowerClock_gate_contract B _).trans
      ((Recognition.fromSpectral x.F.number).toEvents.contract measurableSet_Iic _)
  have hQP (a : Spins n) (v : x.H.E) : ‖Q n a (P v)‖ ≤ ‖v‖ := by
    calc
      _ ≤ ‖Q n a‖ * ‖P v‖ := (Q n a).le_opNorm _
      _ ≤ 1 * ‖P v‖ := mul_le_mul_of_nonneg_right (hn n a) (norm_nonneg _)
      _ ≤ ‖v‖ := by rw [one_mul]; exact hP v
  have hshift (t : ℝ) (v w : x.H.E) :
      pairShiftBlock hB hb Q n (x.F.free t v) (x.F.free t w) =
        (C : ℂ) * ∑ a : Spins n, ∫ k : Shell n, LowerClock.shiftPair (hardShiftData c hB hb)
          (spectator x (x.F.free t (Q n a (P v))) k a) (spectator x (x.F.free t (P w)) k a) := by
    simp only [pairShiftBlock, lowerClock_cut_free, hf, P, C]
  constructor
  · choose m hm₀ hm hmdual using fun a : Spins n =>
      hardShift_shiftIntegral_timed_bound hB hb n (Q n a (P u)) a
    have hentry (t : ℝ) (v : x.H.E) :
        ⟪v, delayFreeConjugate x R t u⟫_ℂ = pairShiftBlock hB hb Q n (x.F.free t u) (x.F.free t v) := by
      simp only [delayFreeConjugate_apply, ← delay_free_adjoint t, adjoint_inner_right, he]
    refine pairShiftFree_of_spin_bounds hC hm₀ hm fun t => ?_
    rw [hentry, hshift, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
      (hmdual a t (P (delayFreeConjugate x R t u))).trans
        (mul_le_mul_of_nonneg_left (hP _) (hm₀ a t)))) hC
  · choose m hm₀ hm hmdual using fun a : Spins n =>
      hardShift_shiftIntegral_reverse_timed_bound hB hb n (P u) a
    have hentry (t : ℝ) (v : x.H.E) :
        ⟪delayFreeConjugate x R.adjoint t u, v⟫_ℂ =
          pairShiftBlock hB hb Q n (x.F.free t v) (x.F.free t u) := by
      simp only [delayFreeConjugate_apply, ← delay_free_adjoint t, adjoint_inner_left, he]
    refine pairShiftFree_of_spin_bounds hC hm₀ hm fun t => ?_
    rw [hentry, hshift, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
      (hmdual a t (Q n a (P (delayFreeConjugate x R.adjoint t u)))).trans
        (mul_le_mul_of_nonneg_left (hQP a _) (hm₀ a t)))) hC

end QG.Scalar.Scattering
