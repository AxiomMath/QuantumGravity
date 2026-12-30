import QG.ScalarModel.Processes

/-! A single schedule for countably many eventual conditions and subpower bounds. -/

namespace QG.Canonical.BH
open ScalarModel Filter

theorem commonSchedule (P : ℕ → ℝ → Prop) (C : ℕ → ℝ) (h : ∀ n, ∀ᶠ R in atTop, P n R) :
    ∃ k : ℝ → ℕ, Monotone k ∧ Tendsto k atTop atTop ∧
      subpower atTop id (fun R => (k R : ℝ)) 0 ∧ subpower atTop id (fun R => C (k R)) 0 ∧
      ∀ᶠ R in atTop, ∀ n ≤ k R, P n R := by
  classical
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have exists_bound (n : ℕ) : ∃ B : ℝ, ∀ R ≥ B,
      (∀ j ≤ n, P j R) ∧ max (n : ℝ) |C n| ≤ R ^ e n := by
    have hP : ∀ᶠ R in atTop, ∀ j ≤ n, P j R := by
      simpa only [Finset.mem_range, Nat.lt_succ_iff] using
        (eventually_all_finset (Finset.range (n + 1))).2 (fun j _ => h j)
    exact eventually_atTop.1
      (hP.and ((tendsto_rpow_atTop (he n)).eventually_ge_atTop (max (n : ℝ) |C n|)))
  choose B hB using exists_bound
  -- Increase each threshold by at least one to bound the eligible indices at each R.
  let T : ℕ → ℝ := Nat.rec (max 1 (B 0)) (fun n prev => max (prev + 1) (B (n + 1)))
  have hBT (n : ℕ) : B n ≤ T n := by
    cases n <;> exact le_max_right _ _
  have hT (n : ℕ) : (n : ℝ) + 1 ≤ T n := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_add]
      exact le_max_left _ _
    | succ n ih =>
      calc
        (n.succ : ℝ) + 1 = ((n : ℝ) + 1) + 1 := by rw [Nat.cast_succ]
        _ ≤ T n + 1 := by linarith only [ih]
        _ ≤ T n.succ := le_max_left _ _
  let eligible (R : ℝ) : Set ℕ := {n | T n ≤ R}
  have bounded (R : ℝ) : BddAbove (eligible R) := by
    obtain ⟨N, hN⟩ := exists_nat_ge R
    refine ⟨N, fun n (hn : T n ≤ R) => ?_⟩
    have hnN : (n : ℝ) ≤ (N : ℝ) :=
      (le_add_of_nonneg_right zero_le_one).trans ((hT n).trans (hn.trans hN))
    exact Nat.cast_le.mp hnN
  let k (R : ℝ) : ℕ := sSup (eligible R)
  have hkMono : Monotone k := by
    intro R S hRS
    exact csSup_le_csSup' (bounded S) (fun n (hn : T n ≤ R) => hn.trans hRS)
  have hkTop : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro n
    filter_upwards [eventually_ge_atTop (T n)] with R hR
    exact le_csSup (bounded R) (show n ∈ eligible R from hR)
  have data : ∀ᶠ R in atTop,
      1 ≤ R ∧ (∀ n ≤ k R, P n R) ∧ max (k R : ℝ) |C (k R)| ≤ R ^ e (k R) := by
    filter_upwards [eventually_ge_atTop (T 0)] with R hR
    have hkR : T (k R) ≤ R := Nat.sSup_mem ⟨0, hR⟩ (bounded R)
    have h_one : 1 ≤ T 0 := by simpa only [Nat.cast_zero, zero_add] using hT 0
    exact ⟨h_one.trans hR, hB (k R) R ((hBT (k R)).trans hkR)⟩
  have growth (ε : ℝ) (hε : 0 < ε) : ∀ᶠ R in atTop, max (k R : ℝ) |C (k R)| ≤ R ^ ε := by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [data, hkTop.eventually_ge_atTop N] with R hR hkN
    have hlarge : 1 / ε < (k R : ℝ) + 1 :=
      hN.trans_le ((Nat.cast_le.mpr hkN).trans (le_add_of_nonneg_right zero_le_one))
    have hexp : e (k R) ≤ ε := by
      dsimp [e]
      apply (div_le_iff₀ (by positivity)).mpr
      simpa only [mul_comm] using ((div_lt_iff₀ hε).mp hlarge).le
    exact hR.2.2.trans (Real.rpow_le_rpow_of_exponent_le hR.1 hexp)
  refine ⟨k, hkMono, hkTop, ?_, ?_, data.mono (fun _ hR => hR.2.1)⟩
  · intro ε hε
    filter_upwards [growth ε hε] with R hR
    have hk_nonneg : 0 ≤ (k R : ℝ) := Nat.cast_nonneg _
    simpa only [id_eq, zero_add, abs_of_nonneg hk_nonneg] using
      (le_max_left (k R : ℝ) |C (k R)|).trans hR
  · intro ε hε
    filter_upwards [growth ε hε] with R hR
    simpa only [id_eq, zero_add] using (le_max_right (k R : ℝ) |C (k R)|).trans hR

end QG.Canonical.BH
