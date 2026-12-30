import QG.Scalar.Integration.Operations.DyadicClockMesh

/-! Dyadic stage transitions with the separation required by the common clock. -/

noncomputable section

open Filter

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH
open private radialDyad_tendsto from QG.Scalar.Integration.Operations.DyadicClockMesh

private theorem radialDyad_strictMono : StrictMono r := by
  unfold r
  exact pow_right_strictMono₀ (by norm_num)

private theorem radialDyad_one_le (j : ℕ) : 1 ≤ r j :=
  one_le_pow₀ (by norm_num)

private theorem radialDyad_spacing (j : ℕ) : r j + 1 ≤ r (j + 1) := by
  change r j + 1 ≤ (2 : ℝ) ^ (j + 1)
  rw [pow_succ]
  change r j + 1 ≤ r j * 2
  linarith [radialDyad_one_le j]

/-- The same physical stage tests and costs can be selected at dyadic starts
whose consecutive indices differ by at least twelve. -/
theorem existsDyadicStageSchedule (A : ScheduleInputs) :
    ∃ (S : StageSchedule A) (p : ℕ → ℕ),
      (∀ n, S.start n = r (p n)) ∧ ∀ n, p n + 12 ≤ p (n + 1) := by
  choose b hb using fun n => eventually_atTop.mp (A.stageEventually n)
  choose k hk using fun n =>
    (radialDyad_tendsto.eventually_ge_atTop (max (b n) (A.startFloor n))).exists
  let p : ℕ → ℕ := Nat.rec (k 0) (fun n prev => max (k (n + 1)) (prev + 12))
  have hp (n : ℕ) : k n ≤ p n := by
    cases n
    · exact le_rfl
    · exact le_max_left _ _
  have hgap (n : ℕ) : p n + 12 ≤ p (n + 1) := le_max_right _ _
  have htest (n : ℕ) : max (b n) (A.startFloor n) ≤ r (p n) :=
    (hk n).trans (radialDyad_strictMono.monotone (hp n))
  let S : StageSchedule A := {
    start := fun n => r (p n)
    first := radialDyad_one_le _
    spacing := fun n => (radialDyad_spacing _).trans
      (radialDyad_strictMono.monotone ((show p n + 1 ≤ p n + 12 by omega).trans (hgap n)))
    floor := fun n => (le_max_right _ _).trans (htest n)
    valid := fun n R hR => hb n R ((le_max_left _ _).trans ((htest n).trans hR)) }
  exact ⟨S, p, fun _ => rfl, hgap⟩

variable {A : ScheduleInputs} (S : StageSchedule A) (p : ℕ → ℕ)
  (hStart : ∀ n, S.start n = r (p n))
  (hGap : ∀ n, p n + 12 ≤ p (n + 1))

private theorem dyadicDepth_mono : Monotone S.dyadicDepth :=
  fun _ _ h => max_le_max le_rfl (S.indexMonotone (radialDyad_strictMono.monotone h))

include hStart in
private theorem le_index_of_dyadicStart {n j : ℕ} (h : p n ≤ j) : n ≤ S.index (r j) :=
  le_csSup (S.eligibleBounded _) (show S.start n ≤ r j from
    (hStart n).le.trans (radialDyad_strictMono.monotone h))

include hStart in
private theorem dyadicDepth_crossing {j : ℕ} (h : S.dyadicDepth j < S.dyadicDepth (j + 1)) :
    p (S.dyadicDepth (j + 1)) = j + 1 := by
  let n := S.index (r (j + 1))
  have hPos : 1 < S.dyadicDepth (j + 1) := (le_max_left _ _).trans_lt h
  have hn : S.dyadicDepth (j + 1) = n := by
    have hN : 1 ≤ n := by
      by_contra! hN
      have hZ : S.dyadicDepth (j + 1) = 1 := max_eq_left hN.le
      omega
    exact max_eq_right hN
  have hNonempty : {m | S.start m ≤ r (j + 1)}.Nonempty := by
    by_contra hNone
    have hEmpty := Set.not_nonempty_iff_eq_empty.mp hNone
    have hZero : n = 0 := by simp [n, StageSchedule.index, hEmpty]
    omega
  have hUpper : p n ≤ j + 1 := by
    apply radialDyad_strictMono.le_iff_le.mp
    rw [← hStart]
    exact Nat.sSup_mem hNonempty (S.eligibleBounded _)
  have hLower : j < p n := by
    by_contra! hBelow
    have hN := le_index_of_dyadicStart S p hStart hBelow
    exact (not_lt_of_ge (hN.trans (le_max_right _ _))) (hn ▸ h)
  rw [hn]
  omega

include hStart hGap in
/-- Consecutive physical dyads stay at the chosen stage or advance by one.
Distinct transition dyads are separated by more than ten indices. -/
theorem StageSchedule.dyadicDepth_spacing :
    (∀ j, S.dyadicDepth (j + 1) = S.dyadicDepth j ∨
      S.dyadicDepth (j + 1) = S.dyadicDepth j + 1) ∧
    ∀ j k, j < k → S.dyadicDepth (j + 1) ≠ S.dyadicDepth j →
      S.dyadicDepth (k + 1) ≠ S.dyadicDepth k → j + 10 < k := by
  have hp : Monotone p := monotone_nat_of_le_succ fun n => by have := hGap n; omega
  have hSeparated {l n : ℕ} (h : l < n) : p l + 12 ≤ p n :=
    (hGap l).trans (hp (Nat.succ_le_of_lt h))
  constructor
  · intro j
    have hd : S.dyadicDepth j ≤ S.dyadicDepth (j + 1) := dyadicDepth_mono S (Nat.le_succ j)
    by_cases hEq : S.dyadicDepth (j + 1) = S.dyadicDepth j
    · exact Or.inl hEq
    · right
      have hCross := dyadicDepth_crossing S p hStart (lt_of_le_of_ne hd (Ne.symm hEq))
      by_contra hJump
      have hGap' := hSeparated (show S.dyadicDepth j + 1 < S.dyadicDepth (j + 1) by omega)
      have hEarlier : p (S.dyadicDepth j + 1) ≤ j := by omega
      have hToo := le_index_of_dyadicStart S p hStart hEarlier
      have hBound : S.index (r j) ≤ S.dyadicDepth j := le_max_right _ _
      omega
  · intro j k hjk hj hk
    have hj' : S.dyadicDepth j < S.dyadicDepth (j + 1) :=
      lt_of_le_of_ne (dyadicDepth_mono S (Nat.le_succ j)) (Ne.symm hj)
    have hk' : S.dyadicDepth k < S.dyadicDepth (k + 1) :=
      lt_of_le_of_ne (dyadicDepth_mono S (Nat.le_succ k)) (Ne.symm hk)
    have hCrossJ := dyadicDepth_crossing S p hStart hj'
    have hCrossK := dyadicDepth_crossing S p hStart hk'
    have hOrder : S.dyadicDepth (j + 1) < S.dyadicDepth (k + 1) :=
      (dyadicDepth_mono S (Nat.succ_le_of_lt hjk)).trans_lt hk'
    have hSeparation := hSeparated hOrder
    omega

end QG.Scalar.Integration
