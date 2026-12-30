import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLowDebit
import QG.Scalar.BlackHoles.Microscopic.Residence.StationarySurvivalEffect

/-! The probability of surviving the squared-mass visit budget on the
original sparse retained prefix tree. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical BigOperators ENNReal

namespace QG.Scalar.Microscopic.StationaryFirstZeroTrace

open private childWord installed sourceEdgeMatrix from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private survivalSubstochastic from QG.Scalar.BlackHoles.Microscopic.Residence.StationarySurvivalEffect
open private lowDebitExponent_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryLowDebit

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {s : IdleLaw.Setting} {d : Mesh s} {F : Barrier} {initial : ℕ}
  (A : Allocation d) (root : UpperLevel (d := d) initial)
  (G : StationaryContactData d) (E : ExteriorFallbackMargins d)

local notation "T" => upperTree A root
local notation "g" => installed A (F := F) (identityData (initial := initial) G) E

private theorem upperTree_low_of_low (hs : 0 ≤ spacing s) (hroot : lowRange d root.val) (i : ℕ) :
    ∀ a : (T).Node i, lowRange d ((T).level i a).val := by
  induction i with
  | zero =>
    intro a
    rw [(T).root_level a]
    exact hroot
  | succ i ih =>
    intro b
    have hparent := ih ((T).parent i b)
    have hlevel : ((T).level (i + 1) b).val ≤ ((T).level i ((T).parent i b)).val :=
      ((T).descends i b).le
    have hmass := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlevel) hs
    refine ((T).level (i + 1) b).property.2.1.resolve_left ?_
    intro hmain
    exact hparent.2.not_ge (hmain.1.trans hmass)

private theorem child_debit (i : ℕ) (a : (T).Node i) (b : (T).Child i a) :
    stationarySquaredDebit s ((T).level i a).val (childWord A root i a b).val =
      IdleLaw.mass s ((T).level i a).val ^ 2 - IdleLaw.mass s ((T).level (i + 1) b.val).val ^ 2 := by
  rcases b with ⟨⟨p, v⟩, hp⟩
  change p = a at hp
  subst p
  rfl

private theorem survivalWordProbability_nonneg (i : ℕ) (a : (T).Node i) (b : (T).Child i a) :
    0 ≤ survivalWordProbability A root (F := F) G E i a b :=
  ((T).row _ (survivalSubstochastic A root (F := F) G E) i a).probability_nonneg b

private theorem survivalWordProbability_sum_le_one (i : ℕ) (a : (T).Node i) :
    (∑ b : (T).Child i a, survivalWordProbability A root (F := F) G E i a b) ≤ 1 :=
  ((T).row _ (survivalSubstochastic A root (F := F) G E) i a).probability_sum_le_one

/-- The bad part of the exact retained row is bounded by the bad part of
the original complete stationary transition. Distinct children use distinct words. -/
theorem sparseSurvival_bad_row_le (i : ℕ) (a : (T).Node i) {loss ε : ℝ} (hε : 0 ≤ ε)
    (htail : (∑' α : IdleLaw.Word, if stationarySquaredDebit s ((T).level i a).val α < loss
      then ENNReal.ofReal (transition (g) ((T).level i a).val α) else 0) ≤ ENNReal.ofReal ε) :
    (∑ b : (T).Child i a, if IdleLaw.mass s ((T).level i a).val ^ 2 -
        IdleLaw.mass s ((T).level (i + 1) b.val).val ^ 2 < loss
      then survivalWordProbability A root (F := F) G E i a b else 0) ≤ ε := by
  let word : (T).Child i a ↪ IdleLaw.Word :=
    (childWord A root i a).trans ⟨Subtype.val, Subtype.val_injective⟩
  let bad (α : IdleLaw.Word) : ℝ≥0∞ :=
    if stationarySquaredDebit s ((T).level i a).val α < loss
      then ENNReal.ofReal (transition (g) ((T).level i a).val α) else 0
  apply (ENNReal.ofReal_le_ofReal_iff hε).mp
  calc
    _ = ∑ b : (T).Child i a, bad (word b) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro b _
        rw [← child_debit A root i a b, survivalWordProbability_eq_transition]
        change _ = bad (childWord A root i a b).val
        dsimp only [bad]
        split_ifs <;> simp
      · intro b _
        split_ifs
        · exact survivalWordProbability_nonneg A root (F := F) G E i a b
        · exact le_rfl
    _ = ∑ α ∈ Finset.univ.map word, bad α := (Finset.sum_map _ _ _).symm
    _ ≤ _ := (ENNReal.sum_le_tsum _).trans htail

/-- With `i` visits completed, the remaining number of visits times the
bad-debit bound pays for any failure to spend the intended squared mass. -/
def stationaryDebitSurvivalWeight (s : IdleLaw.Setting) (N : ℕ) (loss ε : ℝ) (i m : ℕ) : ℝ :=
  ((N : ℝ) - i) * ε + if IdleLaw.mass s m ^ 2 < ((N : ℝ) - i) * loss then 0 else 1

theorem stationaryDebitSurvivalWeight_terminal (N : ℕ) (loss ε : ℝ) (m : ℕ) :
    stationaryDebitSurvivalWeight s N loss ε N m = 1 := by
  simp [stationaryDebitSurvivalWeight, not_lt.mpr (sq_nonneg (IdleLaw.mass s m))]

theorem stationaryDebitSurvivalWeight_root (N : ℕ) (loss ε : ℝ) (m : ℕ)
    (hbudget : IdleLaw.mass s m ^ 2 < N * loss) :
    stationaryDebitSurvivalWeight s N loss ε 0 m = N * ε := by
  simp [stationaryDebitSurvivalWeight, hbudget]

private theorem sparseWeight_row {ι : Type*} [Fintype ι] (N i : ℕ) (hi : i < N)
    (source : ℕ) (dest : ι → ℕ) (p : ι → ℝ) {loss ε : ℝ} (hε : 0 ≤ ε)
    (hp : ∀ b, 0 ≤ p b) (htotal : ∑ b, p b ≤ 1)
    (hbad : (∑ b, if IdleLaw.mass s source ^ 2 - IdleLaw.mass s (dest b) ^ 2 < loss
      then p b else 0) ≤ ε) :
    (∑ b, p b * stationaryDebitSurvivalWeight s N loss ε (i + 1) (dest b)) ≤
      stationaryDebitSurvivalWeight s N loss ε i source := by
  let r := (N : ℝ) - (i + 1 : ℕ)
  have hr : 0 ≤ r := sub_nonneg.mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hi))
  have hnext : (N : ℝ) - i = r + 1 := by dsimp [r]; push_cast; ring
  let bad (b : ι) := IdleLaw.mass s source ^ 2 - IdleLaw.mass s (dest b) ^ 2 < loss
  by_cases hsource : IdleLaw.mass s source ^ 2 < ((N : ℝ) - i) * loss
  · have hpw (b : ι) :
        stationaryDebitSurvivalWeight s N loss ε (i + 1) (dest b) ≤
          r * ε + (if bad b then 1 else 0) := by
      by_cases hb : bad b
      · rw [ite_eq_left hb]
        change r * ε + (if IdleLaw.mass s (dest b) ^ 2 < r * loss then 0 else 1) ≤ r * ε + 1
        split_ifs <;> linarith
      · rw [ite_eq_right hb]
        have hb' : loss ≤ IdleLaw.mass s source ^ 2 - IdleLaw.mass s (dest b) ^ 2 := le_of_not_gt hb
        rw [hnext, add_mul, one_mul] at hsource
        have hdest : IdleLaw.mass s (dest b) ^ 2 < r * loss := by
          linarith only [hsource, hb']
        change r * ε + (if IdleLaw.mass s (dest b) ^ 2 < r * loss then 0 else 1) ≤ _
        rw [ite_eq_left hdest]
    calc
      _ ≤ ∑ b, p b * (r * ε + (if bad b then 1 else 0)) :=
        Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hpw b) (hp b))
      _ = (∑ b, p b) * (r * ε) + ∑ b, if bad b then p b else 0 := by
        simp_rw [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_mul]
      _ ≤ r * ε + ε := add_le_add (mul_le_of_le_one_left (mul_nonneg hr hε) htotal) hbad
      _ = _ := by rw [stationaryDebitSurvivalWeight, ite_eq_left hsource, add_zero, hnext]; ring
  · have hpw (b : ι) : stationaryDebitSurvivalWeight s N loss ε (i + 1) (dest b) ≤ r * ε + 1 := by
      change r * ε + (if IdleLaw.mass s (dest b) ^ 2 < r * loss then 0 else 1) ≤ _
      split_ifs <;> linarith
    calc
      _ ≤ ∑ b, p b * (r * ε + 1) :=
        Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hpw b) (hp b))
      _ = (∑ b, p b) * (r * ε + 1) := by rw [Finset.sum_mul]
      _ ≤ r * ε + 1 := mul_le_of_le_one_left (by positivity) htotal
      _ ≤ _ := by
        rw [stationaryDebitSurvivalWeight, ite_eq_right hsource, hnext, add_mul, one_mul]
        linarith only [hε]

/-- The visit-budget potential has the required conditional mean bound on
the literal retained row whenever the full contact at that level has the debit tail. -/
theorem stationarySurvivalWeight_row_of_debit (N : ℕ) {loss ε : ℝ} (hε : 0 ≤ ε)
    (i : ℕ) (hi : i < N) (a : (T).Node i)
    (htail : (∑' α : IdleLaw.Word, if stationarySquaredDebit s ((T).level i a).val α < loss
      then ENNReal.ofReal (transition (g) ((T).level i a).val α) else 0) ≤ ENNReal.ofReal ε) :
    (∑ b : (T).Child i a, survivalWordProbability A root (F := F) G E i a b *
      stationaryDebitSurvivalWeight s N loss ε (i + 1) ((T).level (i + 1) b.val).val) ≤
      stationaryDebitSurvivalWeight s N loss ε i ((T).level i a).val :=
  sparseWeight_row N i hi _ _ _ hε
    (survivalWordProbability_nonneg A root (F := F) G E i a)
    (survivalWordProbability_sum_le_one A root (F := F) G E i a)
    (sparseSurvival_bad_row_le A root (F := F) G E i a hε htail)

/-- Numerical survival weight of the original retained prefix tree. -/
def stationarySurvivalProbability (N : ℕ) : ℝ :=
  ∑ b : (T).Node N, (T).numerical (sourceEdgeMatrix A (F := F) G E)
    (survivalSubstochastic A root (F := F) G E) N b

/-- After a budget exceeding the source's squared mass in units of the
promised debit, survival costs at most the union bound over all the visits. -/
theorem stationarySurvivalProbability_le_of_debit
    (N : ℕ) {loss ε : ℝ} (hε : 0 ≤ ε) (hbudget : IdleLaw.mass s root.val ^ 2 < N * loss)
    (htail : ∀ i < N, ∀ a : (T).Node i,
      (∑' α : IdleLaw.Word, if stationarySquaredDebit s ((T).level i a).val α < loss
        then ENNReal.ofReal (transition (g) ((T).level i a).val α) else 0) ≤ ENNReal.ofReal ε) :
    stationarySurvivalProbability A root (F := F) G E N ≤ N * ε := by
  rw [← stationaryDebitSurvivalWeight_root N loss ε root.val hbudget]
  refine (T).numerical_survival_le_of_weight (sourceEdgeMatrix A (F := F) G E)
    (survivalSubstochastic A root (F := F) G E) N (fun i m => stationaryDebitSurvivalWeight s N loss ε i m.val)
    ?_ ?_ (fun i hi a => stationarySurvivalWeight_row_of_debit A root (F := F) G E N hε i hi a (htail i hi a))
  · rw [stationaryDebitSurvivalWeight_root N loss ε root.val hbudget]
    positivity
  · intro b
    rw [stationaryDebitSurvivalWeight_terminal]

/-- A sparse root has only sparse surviving descendants, so the common
sparse debit tail suffices at every retained row. -/
theorem sparseSurvivalProbability_le (hs : 0 ≤ spacing s) (hroot : lowRange d root.val)
    (N : ℕ) {loss ε : ℝ} (hε : 0 ≤ ε) (hbudget : IdleLaw.mass s root.val ^ 2 < N * loss)
    (htail : ∀ m, lowRange d m → (∑' α : IdleLaw.Word, if stationarySquaredDebit s m α < loss
      then ENNReal.ofReal (transition (g) m α) else 0) ≤ ENNReal.ofReal ε) :
    stationarySurvivalProbability A root (F := F) G E N ≤ N * ε :=
  stationarySurvivalProbability_le_of_debit A root (F := F) G E N hε hbudget
    (fun i _ a => htail _ (upperTree_low_of_low A root hs hroot i a))

/-- The first natural visit strictly past the squared-mass ratio. -/
def stationaryDebitVisitBudget (s : IdleLaw.Setting) (m : ℕ) (c : ℝ) : ℕ :=
  ⌈IdleLaw.mass s m ^ 2 / (c * length₂ s)⌉₊ + 1

/-- The explicit budget covers the incoming squared mass and rounds it
up by at most two visits. -/
theorem stationaryDebitVisitBudget_bounds (m : ℕ) {c : ℝ} (h : 0 < c * length₂ s) :
    IdleLaw.mass s m ^ 2 < (stationaryDebitVisitBudget s m c : ℝ) * (c * length₂ s) ∧
    (stationaryDebitVisitBudget s m c : ℝ) ≤ IdleLaw.mass s m ^ 2 / (c * length₂ s) + 2 := by
  let q := IdleLaw.mass s m ^ 2 / (c * length₂ s)
  rw [← div_lt_iff₀ h]
  have hceil := Nat.le_ceil q
  have hq : 0 ≤ q := div_nonneg (sq_nonneg _) h.le
  have hceil' := Nat.ceil_lt_add_one hq
  change q < (↑(⌈q⌉₊ + 1) : ℝ) ∧ (↑(⌈q⌉₊ + 1) : ℝ) ≤ q + 2
  push_cast
  exact ⟨by linarith only [hceil], by linarith only [hceil']⟩

/-- Apply the common one-contact debit tail at every surviving visit to
the exact sparse squared-mass budget. -/
theorem sparseSurvivalProbability_le_budget (hs : 0 < spacing s) (hroot : lowRange d root.val)
    {c : ℝ} (hc : 0 < c) (hL : 0 < length₂ s)
    (htail : ∀ m, lowRange d m →
      (∑' α : IdleLaw.Word, if stationarySquaredDebit s m α < c * length₂ s
        then ENNReal.ofReal (transition (g) m α) else 0) ≤
        ENNReal.ofReal (Real.exp (-c * length₂ s))) :
    let N := stationaryDebitVisitBudget s root.val c
    (N : ℝ) ≤ (d.x₀ * s.2.1) ^ 2 / (c * length₂ s) + 2 ∧
    stationarySurvivalProbability A root (F := F) G E N ≤ N * Real.exp (-c * length₂ s) := by
  obtain ⟨hbudget, hcount⟩ := stationaryDebitVisitBudget_bounds root.val (mul_pos hc hL)
  have hmass : 0 ≤ IdleLaw.mass s root.val := mul_nonneg (Nat.cast_nonneg _) hs.le
  have hsq := pow_le_pow_left₀ hmass hroot.2.le 2
  exact ⟨hcount.trans (add_le_add (div_le_div_of_nonneg_right hsq (mul_pos hc hL).le) le_rfl),
    sparseSurvivalProbability_le A root (F := F) G E hs.le hroot _ (Real.exp_nonneg _) hbudget htail⟩

/-- Sparse exhaustion at the checked physical debit rate on the literal
stationary transition tree, using the existing cavity trace accuracy. -/
theorem sparseSurvivalProbability_of_trace {ρ Cmax : ℝ} (hρ : 0 < ρ) (hCmax : 0 < Cmax)
    (hrate : ρ ≤ d.rate) (hCd : d.C ≤ Cmax) (hR : 0 < s.2.1) (hL : 40 * Real.pi ≤ length₂ s)
    (habsorb : Real.log 5 ≤ 2 * stationaryLowDebitRate ρ Cmax * length₂ s)
    (hroot : lowRange d root.val)
    (htrace : ∀ m, lowRange d m → traceLaw (g) m (Real.exp (-length₂ s / d.C))) :
    let c := stationaryLowDebitRate ρ Cmax
    let N := stationaryDebitVisitBudget s root.val c
    (N : ℝ) ≤ (d.x₀ * s.2.1) ^ 2 / (c * length₂ s) + 2 ∧
    stationarySurvivalProbability A root (F := F) G E N ≤ N * Real.exp (-c * length₂ s) := by
  have hc : 0 < stationaryLowDebitRate ρ Cmax :=
    div_pos (lowDebitExponent_pos hρ hCmax) (by norm_num)
  have hLp : 0 < length₂ s := (by positivity : 0 < 40 * Real.pi).trans_le hL
  have hs : 0 < spacing s := div_pos (by positivity) (mul_pos hR hLp)
  exact sparseSurvivalProbability_le_budget A root (F := F) G E hs hroot hc hLp
    (fun m hm => stationarySmallDebit_sparse_of_trace (g) hρ hrate hCd hR hL habsorb hm (htrace m hm))

end QG.Scalar.Microscopic.StationaryFirstZeroTrace
