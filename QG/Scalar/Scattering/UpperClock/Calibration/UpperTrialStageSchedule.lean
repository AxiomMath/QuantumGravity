import QG.Scalar.Scattering.UpperClock.Operators.UpperWindowBorel

/-! A common upper-trial stage schedule paying the finite prices chosen
before the physical dyadic scale. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.RadialDelay

private def trialStageFloor (R : ℕ → ℝ) (n : ℕ) : ℕ :=
  ⌈max (R (n+3)) (Real.exp (↑(n+3) : ℝ))⌉₊ + 2

private def trialStageExponent (R : ℕ → ℝ) : ℕ → ℕ
  | 0 => trialStageFloor R 0
  | n + 1 => max ((n+5) * trialStageExponent R n) (trialStageFloor R (n+1))

private abbrev trialStageOnset (R : ℕ → ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ trialStageExponent R n

private theorem trialStageFloor_le (R : ℕ → ℝ) (n : ℕ) :
    trialStageFloor R n ≤ trialStageExponent R n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _

private theorem trialStageOnset_lower (R : ℕ → ℝ) (n : ℕ) :
    max (R (n+3)) (Real.exp (↑(n+3) : ℝ)) ≤ trialStageOnset R n := by
  let b := max (R (n+3)) (Real.exp (↑(n+3) : ℝ))
  have hb : ⌈b⌉₊ ≤ trialStageExponent R n :=
    (Nat.le_add_right _ _).trans (trialStageFloor_le R n)
  have hpow : (↑⌈b⌉₊ : ℝ) ≤ (2 : ℝ)^⌈b⌉₊ := by exact_mod_cast (show ⌈b⌉₊ < 2^⌈b⌉₊ from Nat.lt_two_pow_self).le
  exact (Nat.le_ceil b).trans (hpow.trans (pow_le_pow_right₀ (by norm_num) hb))

private theorem trialStageOnset_cost (R : ℕ → ℝ) (n : ℕ) :
    R (n+3) ≤ trialStageOnset R n :=
  (le_max_left _ _).trans (trialStageOnset_lower R n)

private theorem trialStageOnset_exp (R : ℕ → ℝ) (n : ℕ) :
    Real.exp (↑(n+3) : ℝ) ≤ trialStageOnset R n :=
  (le_max_right _ _).trans (trialStageOnset_lower R n)

private theorem trialStageOnset_four_le (R : ℕ → ℝ) (n : ℕ) : 4 ≤ trialStageOnset R n := by
  have hn : 2 ≤ trialStageExponent R n := (Nat.le_add_left _ _).trans (trialStageFloor_le R n)
  exact (show (4 : ℝ) = 2^2 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) hn)

private theorem trialStageOnset_succ (R : ℕ → ℝ) (n : ℕ) :
    trialStageOnset R n ^ (n+5) ≤ trialStageOnset R (n+1) := by
  rw [← pow_mul, Nat.mul_comm]
  exact pow_le_pow_right₀ (by norm_num) (le_max_left _ _)

private theorem trialStageOnset_mono (R : ℕ → ℝ) : Monotone (trialStageOnset R) := by
  apply monotone_nat_of_le_succ
  intro n
  refine (le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 4).trans (trialStageOnset_four_le R n))
    (by omega : n+5 ≠ 0)).trans (trialStageOnset_succ R n)

private theorem trialStageIndex_exists (R : ℕ → ℝ) (r : ℝ) :
    ∃ n : ℕ, r < trialStageOnset R (n+1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt r
  refine ⟨n, hn.trans_le ?_⟩
  have h := Real.add_one_le_exp (↑((n+1)+3) : ℝ)
  have h' : (n : ℝ) ≤ (↑((n+1)+3) : ℝ) + 1 := by push_cast; linarith
  exact (h'.trans h).trans (trialStageOnset_exp R _)

private def trialStageIndex (R : ℕ → ℝ) (r : ℝ) : ℕ :=
  Nat.find (trialStageIndex_exists R r)

private theorem trialStageIndex_spec (R : ℕ → ℝ) (r : ℝ) :
    r < trialStageOnset R (trialStageIndex R r+1) :=
  Nat.find_spec (trialStageIndex_exists R r)

private theorem trialStageIndex_le_of_lt (R : ℕ → ℝ) {r : ℝ} {n : ℕ}
    (h : r < trialStageOnset R (n+1)) : trialStageIndex R r ≤ n :=
  Nat.find_min' (trialStageIndex_exists R r) h

private theorem trialStageOnset_le_of_index (R : ℕ → ℝ) {r : ℝ}
    (h₀ : trialStageOnset R 0 ≤ r) :
    trialStageOnset R (trialStageIndex R r) ≤ r := by
  cases h : trialStageIndex R r with
  | zero => exact h₀
  | succ n =>
    by_contra! hlt
    have := trialStageIndex_le_of_lt R (n := n) hlt
    omega

private theorem trialStageIndex_mono (R : ℕ → ℝ) : Monotone (trialStageIndex R) :=
  fun _ s h => trialStageIndex_le_of_lt R (h.trans_lt (trialStageIndex_spec R s))

private theorem trialStageIndex_tendsto (R : ℕ → ℝ) :
    Tendsto (trialStageIndex R) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (trialStageOnset R n)] with r hr
  by_contra! h
  exact (not_lt_of_ge hr) ((trialStageIndex_spec R r).trans_le (trialStageOnset_mono R h))

/-- Any prescribed finite stagewise onset can be paid on one canonical
window schedule. Beyond its first onset the actual stage has paid its
own price, and passing to the next dyad advances by at most one stage. -/
theorem exists_trialWindows_of_stageThreshold (R : ℕ → ℝ)
    {high δ : ℝ} (hHigh : 0 < high) (hδ : δ ∈ Ioo 0 1) (fastStart : ℕ) :
    ∃ (W : Windows) (d : ℕ → ℕ), W.high = high ∧ W.δ = δ ∧ W.fastStart = fastStart ∧
      (∀ r, 3 ≤ W.stage r) ∧
      (∀ r ≥ (2 : ℝ)^(d 0), R (W.stage r) ≤ r) ∧
      (∀ r, W.stage (2*r) ≤ W.stage r + 1) ∧
      (∀ n, 4 ≤ (2 : ℝ)^(d n)) ∧
      (∀ n, ((2 : ℝ)^(d n))^(n+5) ≤ (2 : ℝ)^(d (n+1))) ∧
      (∀ n r, r ∈ Ico ((2 : ℝ)^(d n)) ((2 : ℝ)^(d (n+1))) → W.stage r = n+3) := by
  let W : Windows :=
    { high := high
      positive := hHigh
      δ := δ
      ratio := hδ
      stage := fun r => trialStageIndex R r + 3
      increasing := fun _ _ h => Nat.add_le_add_right (trialStageIndex_mono R h) _
      unbounded := by
        apply tendsto_atTop.2
        intro n
        filter_upwards [(tendsto_atTop.mp (trialStageIndex_tendsto R)) n] with r hr
        exact hr.trans (Nat.le_add_right _ _)
      slow := by
        filter_upwards [eventually_ge_atTop (trialStageOnset R 0)] with r hr
        have hpos := zero_lt_one.trans_le ((by norm_num : (1 : ℝ) ≤ 4).trans
          ((trialStageOnset_four_le R 0).trans hr))
        have he := (trialStageOnset_exp R (trialStageIndex R r)).trans
          (trialStageOnset_le_of_index R hr)
        have hlog := Real.log_le_log (Real.exp_pos _) he
        rw [Real.log_exp] at hlog
        have hlog' := Real.log_le_log hpos (show r ≤ 1+r by linarith)
        exact hlog.trans (hlog'.trans (by linarith))
      fastStart := fastStart }
  refine ⟨W, trialStageExponent R, rfl, rfl, rfl, fun _ => Nat.le_add_left _ _,
    fun r hr => ?_, fun r => ?_, trialStageOnset_four_le R, trialStageOnset_succ R, fun n r hr => ?_⟩
  · exact (trialStageOnset_cost R _).trans (trialStageOnset_le_of_index R hr)
  · have h := trialStageIndex_spec R r
    have hT := trialStageOnset_four_le R (trialStageIndex R r+1)
    have hstep : trialStageOnset R (trialStageIndex R r+1)^4 ≤
        trialStageOnset R ((trialStageIndex R r+1)+1) :=
      (pow_le_pow_right₀ ((by norm_num : (1 : ℝ) ≤ 4).trans hT) (by omega)).trans
        (trialStageOnset_succ R (trialStageIndex R r+1))
    have ha : 2*r < 2 * trialStageOnset R (trialStageIndex R r+1) := by linarith
    have hb : 2 * trialStageOnset R (trialStageIndex R r+1) ≤
        trialStageOnset R (trialStageIndex R r+1)^4 := by
      let T := trialStageOnset R (trialStageIndex R r+1)
      have h₀ : 1 ≤ T := by linarith
      have h₂ : 2 ≤ T := by linarith
      change 2*T ≤ T^4
      calc
        2*T ≤ T*T := mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans h₀)
        _ = T^2 := (pow_two T).symm
        _ ≤ T^4 := pow_le_pow_right₀ h₀ (by decide)
    have h' := ha.trans_le (hb.trans hstep)
    have hI := trialStageIndex_le_of_lt R h'
    change trialStageIndex R (2*r) + 3 ≤ trialStageIndex R r + 3 + 1
    omega
  · have h₁ : trialStageIndex R r ≤ n := trialStageIndex_le_of_lt R hr.2
    have h₂ : n ≤ trialStageIndex R r := by
      by_contra! h
      exact (not_lt_of_ge hr.1) ((trialStageIndex_spec R r).trans_le (trialStageOnset_mono R h))
    change trialStageIndex R r + 3 = n+3
    omega

end QG.Scalar.Scattering
