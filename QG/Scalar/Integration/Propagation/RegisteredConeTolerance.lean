import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialProfiles
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Angular widths in the order of `sp:II:qu:cone`. The price may depend on the already
chosen kernels, widths and polynomials. The same bound holds down to every smaller
tolerance. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredContinuation

open Canonical.CellRegion

set_option autoImplicit false

/-- Price of the angular loss through three real derivatives on the
weak energy shell. -/
def coneJetPrice (j : ℕ) : ℝ :=
  Real.exp (-(j : ℝ)^2) * ((1 + 4 * bandScale j ^ 16) ^ (2*j))⁻¹

theorem coneJetPrice_pos (j : ℕ) : 0 < coneJetPrice j := by
  unfold coneJetPrice
  positivity

private theorem cone_loss_zero (C : ℝ) :
    Tendsto (fun t : ℝ => C * Real.sqrt t * Real.log (2 / t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hq : (0 : ℝ) < 1/4 := by norm_num
  have hp : Tendsto (fun t : ℝ => t ^ (1/4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1/4 : ℝ) (.inr hq.le)).continuousWithinAt
      (s := Ioi 0)
    simpa only [ContinuousWithinAt, Real.zero_rpow hq.ne'] using h
  have h := (((hp.const_mul (Real.log 2)).sub
    (tendsto_log_mul_rpow_nhdsGT_zero hq)).pow 2).const_mul C
  simp only [mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with t ht
  have hpos : 0 < t := ht
  change C * (Real.log 2 * t ^ (1/4 : ℝ) - Real.log t * t ^ (1/4 : ℝ)) ^ 2 = _
  rw [← sub_mul, mul_pow, ← Real.rpow_mul_natCast hpos.le,
    show (1/4 : ℝ) * ((2 : ℕ) : ℝ) = 1/2 by norm_num, ← Real.sqrt_eq_rpow,
    Real.log_div (by norm_num) hpos.ne']
  ring

/-- Retain the original support cap and any stage-dependent near-zero
threshold required by the shell estimate. No uniformity in j is used. -/
theorem exists_cone_tolerance (C cap : ℕ → ℝ) (hcap : ∀ j, 0 < cap j) :
    ∃ ε : ℕ → ℝ, Antitone ε ∧ (∀ j, 0 < ε j) ∧ (∀ j, ε j ≤ trialProfiles.epsilon j) ∧
      (∀ j, ε j < cap j) ∧
      ∀ j t, 0 < t → t ≤ ε j →
        C j * Real.sqrt t * Real.log (2 / t) ^ 2 ≤ coneJetPrice j := by
  have localBound (j : ℕ) : ∃ d > (0 : ℝ), ∀ t ∈ Ioo 0 d,
      C j * Real.sqrt t * Real.log (2 / t) ^ 2 ≤ coneJetPrice j := by
    have h := (cone_loss_zero (C j)).eventually (gt_mem_nhds (coneJetPrice_pos j))
    exact mem_nhdsGT_iff_exists_Ioo_subset.mp (h.mono fun _ ht => ht.le)
  choose d hd bound using localBound
  let width (j : ℕ) := min (trialProfiles.epsilon j) (min (cap j / 2) (d j / 2))
  have hw (j : ℕ) : 0 < width j :=
    lt_min (trialProfiles.epsilon_pos j) (lt_min (half_pos (hcap j)) (half_pos (hd j)))
  let ε : ℕ → ℝ := Nat.rec (width 0) fun j e => min e (width (j+1))
  have small (j) : 0 < ε j ∧ ε j ≤ width j := by
    induction j with
    | zero => exact ⟨hw 0, le_rfl⟩
    | succ j ih => exact ⟨lt_min ih.1 (hw _), min_le_right _ _⟩
  have half (j) := (small j).2.trans (min_le_right _ _)
  refine ⟨ε, antitone_nat_of_succ_le (fun _ => min_le_left _ _), fun j => (small j).1,
    fun j => (small j).2.trans (min_le_left _ _),
    fun j => ((half j).trans (min_le_left _ _)).trans_lt (half_lt_self (hcap j)), ?_⟩
  exact fun j t ht he =>
    bound j t ⟨ht, (he.trans ((half j).trans (min_le_right _ _))).trans_lt (half_lt_self (hd j))⟩

/-- Replace just the angular width of the registered profiles. -/
def coneProfiles (ε : ℕ → ℝ) (mono : Antitone ε) (positive : ∀ j, 0 < ε j)
    (small : ∀ j, ε j ≤ trialProfiles.epsilon j) : Profiles :=
  { trialProfiles with
    epsilon := ε
    epsilon_pos := positive
    epsilon_decreasing := mono
    epsilon_limit := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      trialProfiles.epsilon_limit (fun j => (positive j).le) small
    epsilon_small := fun j hj => (mul_le_mul_of_nonneg_left (small j) (by norm_num : (0:ℝ) ≤ 4)).trans_lt
      (trialProfiles.epsilon_small j hj) }

end QG.Scalar.Integration.RegisteredContinuation
