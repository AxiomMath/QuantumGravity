import QG.Scalar.BlackHoles.Records.Histories.LowMassDrift
import QG.Scalar.BlackHoles.Records.Histories.HistoryEventMarginal
import QG.Scalar.BlackHoles.Records.Histories.ThermalRound

/-! Killed first moment contraction for the numerical finite thermal drive. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- One-step finite conditioning under the full path law. The factor f
has to be determined before this port. -/
private theorem fullProbability_contact_expectation (hR : 0 < R) (u : t.Port)
    (f : Path t → ℝ)
    (hf : ∀ π π' : Path t, (∀ j : t.Port, j.val < u.val → π j = π' j) → f π = f π')
    (G : ℕ → Fin (s₀ + 1) → ℝ) :
    (∑ π : Path t, Driven.probability t π * (f π * G (prior t π u.val) (π u))) =
      ∑ π : Path t, Driven.probability t π *
        (f π * ∑ k : Fin (s₀ + 1), contactLaw t u (prior t π u.val) k.val * G (prior t π u.val) k) := by
  let left (π : Path t) := f π * G (prior t π u.val) (π u)
  let right (π : Path t) :=
    f π * ∑ k : Fin (s₀ + 1), contactLaw t u (prior t π u.val) k.val * G (prior t π u.val) k
  change (∑ π, Driven.probability t π * left π) = ∑ π, Driven.probability t π * right π
  rw [fullProbability_prefix_expectation t hR (Nat.succ_le_of_lt u.isLt) left (by
      intro π π' h
      have h' (j : t.Port) (hj : j.val < u.val) := h j (Nat.lt_succ_of_lt hj)
      dsimp only [left]
      rw [hf _ _ h', prior_eq_of_prefix_agrees t h', h u (Nat.lt_succ_self _)]),
    fullProbability_prefix_expectation t hR u.isLt.le right (by
      intro π π' h
      dsimp only [right]
      rw [hf _ _ h, prior_eq_of_prefix_agrees t h])]
  let L (π : Path t) := pathLaw t π (u.val + 1) * left π
  let P (π : Path t) := pathLaw t π u.val
  have hpos (m : ℕ) : 0 < continuationCount t m := by unfold continuationCount; positivity
  have hc : continuationCount t u.val = (s₀ + 1) * continuationCount t (u.val + 1) := by
    have he : t.slots * t.rounds - u.val = t.slots * t.rounds - (u.val + 1) + 1 := by
      have := u.isLt
      omega
    rw [continuationCount, continuationCount, he, pow_succ, mul_comm]
  apply (div_eq_div_iff (hpos _).ne' (hpos _).ne').mpr
  change (∑ π, L π) * continuationCount t u.val =
    (∑ π, P π * right π) * continuationCount t (u.val + 1)
  have hrec (π : Path t) : pathLaw t π (u.val + 1) =
      P π * contactLaw t u (prior t π u.val) (π u).val :=
    historyWeight_succ t (fun i s k => contactLaw t i s k.val) π u
  let shift (k : Fin (s₀ + 1)) : Path t ≃ Path t := Equiv.addRight (Pi.single u k)
  have hshift (π : Path t) (k : Fin (s₀ + 1)) :
      L (shift k π) = (P π * f π) *
        (contactLaw t u (prior t π u.val) (π u + k).val * G (prior t π u.val) (π u + k)) := by
    have hsame (j : t.Port) (hj : j.val < u.val) : (shift k π) j = π j := by
      change π j + (Pi.single u k : Path t) j = π j
      rw [Pi.single_eq_of_ne (ne_of_lt (show j < u from hj)), add_zero]
    have hPu : P (shift k π) = P π := by
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j.val < u.val
      · have hp := prior_eq_of_prefix_agrees t (fun i hi => hsame i (hi.trans hj))
        simp only [ite_eq_left hj, hp, hsame j hj]
      · simp only [ite_eq_right hj]
    have hlast : (shift k π) u = π u + k := by
      change π u + (Pi.single u k : Path t) u = _
      rw [Pi.single_eq_same]
    dsimp only [L, left]
    rw [hrec, hPu, hf _ _ hsame, prior_eq_of_prefix_agrees t hsame, hlast]
    ring
  have hsum : (s₀ + 1 : ℝ) * (∑ π, L π) = ∑ π, P π * right π := by
    calc
      _ = ∑ _ : Fin (s₀ + 1), ∑ π, L π := by simp
      _ = ∑ k : Fin (s₀ + 1), ∑ π, L (shift k π) :=
        Finset.sum_congr rfl fun k _ => ((shift k).sum_comp L).symm
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro π _
        simp only [hshift, ← Finset.mul_sum]
        have hsum := Equiv.sum_comp (Equiv.addLeft (π u))
          (fun k => contactLaw t u (prior t π u.val) k.val * G (prior t π u.val) k)
        change (∑ k, contactLaw t u (prior t π u.val) (π u + k).val *
          G (prior t π u.val) (π u + k)) = _ at hsum
        rw [hsum]
        simp only [right, mul_assoc]
  rw [hc, ← hsum]
  ring

/-- At a contact, ordinary expected energy accounts for the full physical
debit, including the exact finite occupation cap. -/
theorem contactMeanEnergy_eq_sub (hR : 0 < R) (u : t.Port) {s : ℕ} (hs : s ≤ s₀) :
    (∑ k : Fin (s₀ + 1), contactLaw t u s k.val *
      massLevel d R (s - k.val * t.freq u)) =
      massLevel d R s - gap d R * contactMeanDebit t u s := by
  let p (k : Fin (s₀ + 1)) := contactLaw t u s k.val
  let j := t.freq u
  have hterm (k : Fin (s₀ + 1)) :
      p k * massLevel d R (s - k.val * j) =
      p k * massLevel d R s - gap d R * (((k.val * j : ℕ) : ℝ) * p k) := by
    by_cases hk : p k = 0
    · simp [hk]
    · have hks : k.val * j ≤ s := contactLaw_support t u hk
      simp only [massLevel]
      rw [Nat.cast_sub hks]
      ring
  change (∑ k, p k * massLevel d R (s - k.val * j)) = _
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [show (∑ k, p k) = 1 from contactLaw_sum t hR u hs, one_mul]
  rfl

/-- Energy is counted only while the body dimension is greater than one. -/
def lowMassKilledEnergy (d : Mesh) (R : ℝ) (s : ℕ) : ℝ :=
  if 1 < D d R s then massLevel d R s else 0

/-- The mesh-dependent coefficient in the small-product debit. -/
def lowMassContractionRate (d : Mesh) : ℝ :=
  2 * Real.exp (-1) * min (Real.log 2 / d.rate) (1 / (2 * d.rate))

/-- On every monopole port record the squared physical frequency; all
other ports contribute zero. -/
def lowMassPortExposure (u : t.Port) : ℝ :=
  if t.lineAt u = monopole then massLevel d R (t.freq u) ^ 2 else 0

private theorem massLevel_mono_atRadius (d : Mesh) {R : ℝ} (hR : 0 < R) :
    Monotone (massLevel d R) := fun _ _ h =>
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (div_pos d.positive.2.1 hR).le

/-- The conditional killed first moment contracts exponentially at each
eligible monopole port and is nonincreasing at every other port. -/
theorem lowMassKilledEnergy_contact_le (hR : 0 < R) (u : t.Port) {s : ℕ}
    (hs : s ≤ s₀)
    (hsmall : t.lineAt u = monopole →
      massLevel d R s * massLevel d R (t.freq u) ≤ 1 / 4 ∧
      2 * (massLevel d R s * massLevel d R (t.freq u)) ≤
        min (Real.log 2 / d.rate) (1 / (2 * d.rate))) :
    (∑ k : Fin (s₀ + 1), contactLaw t u s k.val *
      lowMassKilledEnergy d R (s - k.val * t.freq u)) ≤
      Real.exp (-(lowMassContractionRate d * lowMassPortExposure t u)) *
        lowMassKilledEnergy d R s := by
  let p (k : Fin (s₀ + 1)) := contactLaw t u s k.val
  let E := massLevel d R s
  let q := lowMassContractionRate d * lowMassPortExposure t u
  by_cases halive : 1 < D d R s
  · rw [lowMassKilledEnergy, ite_eq_left halive]
    have hle : (∑ k, p k * lowMassKilledEnergy d R (s - k.val * t.freq u)) ≤
        ∑ k, p k * massLevel d R (s - k.val * t.freq u) := by
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ (contactLaw_nonneg t hR u _ _)
      unfold lowMassKilledEnergy
      split
      · rfl
      · exact (massLevel_mono_atRadius d hR (Nat.zero_le _)).trans' (by simp [massLevel])
    change _ ≤ Real.exp (-q) * E
    refine hle.trans ?_
    by_cases hmono : t.lineAt u = monopole
    · rw [contactMeanEnergy_eq_sub t hR u hs]
      have hd := monopole_contactMeanMassDebit_smallProduct t hR u hmono hs halive
        (hsmall hmono).1 (hsmall hmono).2
      have hd' : q * E ≤ gap d R * contactMeanDebit t u s := by
        dsimp only [q, E, lowMassContractionRate, lowMassPortExposure]
        rw [ite_eq_left hmono]
        convert hd using 1
        ring
      calc
        _ ≤ (1 - q) * E := by linarith only [hd']
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
          linarith only [Real.add_one_le_exp (-q)]) (by
            exact mul_nonneg (Nat.cast_nonneg _) (div_pos d.positive.2.1 hR).le)
    · have hq : q = 0 := by simp [q, lowMassPortExposure, hmono]
      rw [hq, neg_zero, Real.exp_zero, one_mul]
      calc
        _ ≤ ∑ k, p k * E := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (massLevel_mono_atRadius d hR (Nat.sub_le _ _)) (contactLaw_nonneg t hR u _ _)
        _ = E := by rw [← Finset.sum_mul, show (∑ k, p k) = 1 from
          contactLaw_sum t hR u hs, one_mul]
  · have hd (k : Fin (s₀ + 1)) : ¬ 1 < D d R (s - k.val * t.freq u) := fun h =>
      halive (h.trans_le (dimension_mono d hR (Nat.sub_le _ _)))
    simp only [lowMassKilledEnergy, ite_eq_right halive, ite_eq_right (hd _),
      mul_zero, Finset.sum_const_zero, le_rfl]

/-- Killed first moment on the initial upper-cutoff event. The event is fixed
at entry and stays in the expectation at every later date. -/
def lowMassKilledMoment (entry cap m : ℕ) : ℝ :=
  ∑ π : Path t, Driven.probability t π *
    (if prior t π entry ≤ cap then lowMassKilledEnergy d R (prior t π m) else 0)

private theorem lowMassKilledMoment_step (hR : 0 < R) {entry cap : ℕ} (u : t.Port)
    (hentry : entry ≤ u.val)
    (hsmall : t.lineAt u = monopole →
      massLevel d R cap * massLevel d R (t.freq u) ≤ 1 / 4 ∧
      2 * (massLevel d R cap * massLevel d R (t.freq u)) ≤
        min (Real.log 2 / d.rate) (1 / (2 * d.rate))) :
    lowMassKilledMoment t entry cap (u.val + 1) ≤
      Real.exp (-(lowMassContractionRate d * lowMassPortExposure t u)) *
        lowMassKilledMoment t entry cap u.val := by
  let χ (π : Path t) := if prior t π entry ≤ cap then (1 : ℝ) else 0
  let G (s : ℕ) (k : Fin (s₀ + 1)) := lowMassKilledEnergy d R (s - k.val * t.freq u)
  let a := Real.exp (-(lowMassContractionRate d * lowMassPortExposure t u))
  have hχ (π π' : Path t) (hp : ∀ j : t.Port, j.val < u.val → π j = π' j) : χ π = χ π' := by
    dsimp only [χ]
    rw [prior_eq_of_prefix_agrees t (fun j hj => hp j (hj.trans_le hentry))]
  have htest (π : Path t) (m : ℕ) :
      (if prior t π entry ≤ cap then lowMassKilledEnergy d R (prior t π m) else 0) =
        χ π * lowMassKilledEnergy d R (prior t π m) := by
    by_cases he : prior t π entry ≤ cap <;> simp [χ, he]
  simp only [lowMassKilledMoment, htest]
  have he := fullProbability_contact_expectation t hR u χ hχ G
  simp only [G, ← prior_succ t] at he
  rw [he, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro π _
  by_cases he' : prior t π entry ≤ cap
  · have hcap : prior t π u.val ≤ cap := (prior_antitone t π hentry).trans he'
    have hc (hm : t.lineAt u = monopole) :
        massLevel d R (prior t π u.val) * massLevel d R (t.freq u) ≤ 1 / 4 ∧
        2 * (massLevel d R (prior t π u.val) * massLevel d R (t.freq u)) ≤
          min (Real.log 2 / d.rate) (1 / (2 * d.rate)) := by
      have hω : 0 ≤ massLevel d R (t.freq u) :=
        mul_nonneg (Nat.cast_nonneg _) (div_pos d.positive.2.1 hR).le
      have hEe := mul_le_mul_of_nonneg_right (massLevel_mono_atRadius d hR hcap) hω
      exact ⟨hEe.trans (hsmall hm).1, (mul_le_mul_of_nonneg_left hEe (by norm_num)).trans (hsmall hm).2⟩
    have hh := mul_le_mul_of_nonneg_left
      (lowMassKilledEnergy_contact_le t hR u (Nat.sub_le _ _) hc) (path_probability_nonneg t hR π)
    simp only [χ, ite_eq_left he', one_mul]
    rw [mul_left_comm (Real.exp _) (Driven.probability t π)]
    exact hh
  · simp only [χ, ite_eq_right he', zero_mul, mul_zero, le_rfl]

/-- Total monopole exposure within the specified consecutive prefix interval. -/
def lowMassExposure (entry m : ℕ) : ℝ :=
  ∑ u : t.Port, if entry ≤ u.val ∧ u.val < m then lowMassPortExposure t u else 0

private theorem lowMassExposure_succ {entry : ℕ} (u : t.Port) (he : entry ≤ u.val) :
    lowMassExposure t entry (u.val + 1) =
      lowMassExposure t entry u.val + lowMassPortExposure t u := by
  have h (j : t.Port) :
      (if entry ≤ j.val ∧ j.val < u.val + 1 then lowMassPortExposure t j else 0) =
        (if entry ≤ j.val ∧ j.val < u.val then lowMassPortExposure t j else 0) +
        (if j = u then lowMassPortExposure t j else 0) := by
    by_cases hj : j = u
    · subst j
      simp [he]
    · have hn : j.val ≠ u.val := fun h => hj (Fin.ext h)
      simp only [hj, ite_false, add_zero, show j.val < u.val + 1 ↔ j.val < u.val by omega]
  simp only [lowMassExposure, h, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Iterate the contact contraction through any physical prefix interval.
The exponent is the sum of the actual monopole frequencies squared. -/
theorem lowMassKilledMoment_le_exp (hR : 0 < R) {entry cap m : ℕ}
    (hentry : entry ≤ m) (hm : m ≤ t.slots * t.rounds)
    (hsmall : ∀ u : t.Port, entry ≤ u.val → u.val < m → t.lineAt u = monopole →
      massLevel d R cap * massLevel d R (t.freq u) ≤ 1 / 4 ∧
      2 * (massLevel d R cap * massLevel d R (t.freq u)) ≤
        min (Real.log 2 / d.rate) (1 / (2 * d.rate))) :
    lowMassKilledMoment t entry cap m ≤
      Real.exp (-(lowMassContractionRate d * lowMassExposure t entry m)) *
        lowMassKilledMoment t entry cap entry := by
  induction m with
  | zero =>
    have he : entry = 0 := Nat.eq_zero_of_le_zero hentry
    subst entry
    simp [lowMassExposure]
  | succ m ih =>
    by_cases hlast : entry = m + 1
    · subst entry
      have hz : lowMassExposure t (m + 1) (m + 1) = 0 :=
        Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => h.2.not_ge h.1)
      simp [hz]
    · have he : entry ≤ m := by omega
      let u : t.Port := ⟨m, hm⟩
      have hlocal := lowMassKilledMoment_step t hR u he (hsmall u he (Nat.lt_succ_self _))
      have hprev := ih he (Nat.le_of_succ_le hm) (fun v h₁ h₂ => hsmall v h₁ (Nat.lt_succ_of_lt h₂))
      change lowMassKilledMoment t entry cap (u.val + 1) ≤ _
      calc
        _ ≤ Real.exp (-(lowMassContractionRate d * lowMassPortExposure t u)) *
            lowMassKilledMoment t entry cap u.val := hlocal
        _ ≤ Real.exp (-(lowMassContractionRate d * lowMassPortExposure t u)) *
            (Real.exp (-(lowMassContractionRate d * lowMassExposure t entry u.val)) *
              lowMassKilledMoment t entry cap entry) :=
          mul_le_mul_of_nonneg_left hprev (Real.exp_pos _).le
        _ = _ := by
          change _ = Real.exp (-(lowMassContractionRate d * lowMassExposure t entry (u.val+1))) * _
          rw [lowMassExposure_succ t u he, mul_add, neg_add, Real.exp_add]
          ring

/-- The surviving event is priced by a positive lower bound for its
physical energy. -/
theorem lowMassAlive_weighted_le_moment (hR : 0 < R) (entry cap m : ℕ) :
    Real.sqrt (Real.log 2 / d.rate) *
      pathEventWeight t (fun π => prior t π entry ≤ cap ∧ 1 < D d R (prior t π m)) ≤
      lowMassKilledMoment t entry cap m := by
  unfold pathEventWeight lowMassKilledMoment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro π _
  by_cases he : prior t π entry ≤ cap
  · by_cases ha : 1 < D d R (prior t π m)
    · have hz : 0 ≤ massLevel d R (prior t π m) :=
        mul_nonneg (Nat.cast_nonneg _) (div_pos d.positive.2.1 hR).le
      have hE := Real.sqrt_le_sqrt (massLevel_sq_ge_of_one_lt_dimension d ha)
      rw [Real.sqrt_sq hz] at hE
      simp only [he, ha, true_and, ite_true, lowMassKilledEnergy]
      exact (mul_le_mul_of_nonneg_right hE (path_probability_nonneg t hR π)).trans_eq (mul_comm _ _)
    · simp [he, ha, lowMassKilledEnergy]
  · simp [he]

theorem lowMassKilledMoment_entry_le (hR : 0 < R) (entry cap : ℕ) :
    lowMassKilledMoment t entry cap entry ≤ massLevel d R cap *
      pathEventWeight t (fun π => prior t π entry ≤ cap) := by
  unfold pathEventWeight lowMassKilledMoment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro π _
  by_cases he : prior t π entry ≤ cap
  · have hm := massLevel_mono_atRadius d hR he
    have hz : 0 ≤ massLevel d R cap := mul_nonneg (Nat.cast_nonneg _) (div_pos d.positive.2.1 hR).le
    have hkill : lowMassKilledEnergy d R (prior t π entry) ≤ massLevel d R cap := by
      unfold lowMassKilledEnergy
      split
      · exact hm
      · exact hz
    simp only [he, ite_true]
    exact (mul_le_mul_of_nonneg_left hkill (path_probability_nonneg t hR π)).trans_eq (mul_comm _ _)
  · simp [he]

/-- Exposure controls the probability still outside dimension one on the
original entry-cutoff event, with no assumption on its initial probability. -/
theorem lowMassAlive_event_le_exp (hR : 0 < R) {entry cap m : ℕ}
    (hentry : entry ≤ m) (hm : m ≤ t.slots * t.rounds)
    (hsmall : ∀ u : t.Port, entry ≤ u.val → u.val < m → t.lineAt u = monopole →
      massLevel d R cap * massLevel d R (t.freq u) ≤ 1 / 4 ∧
      2 * (massLevel d R cap * massLevel d R (t.freq u)) ≤
        min (Real.log 2 / d.rate) (1 / (2 * d.rate))) :
    pathEventWeight t (fun π => prior t π entry ≤ cap ∧ 1 < D d R (prior t π m)) ≤
      (Real.exp (-(lowMassContractionRate d * lowMassExposure t entry m)) *
        (massLevel d R cap * pathEventWeight t (fun π => prior t π entry ≤ cap))) /
        Real.sqrt (Real.log 2 / d.rate) := by
  have hpos : 0 < Real.sqrt (Real.log 2 / d.rate) :=
    Real.sqrt_pos.2 (div_pos (Real.log_pos (by norm_num)) d.positive.2.2.2.2.2.1)
  apply (le_div_iff₀ hpos).mpr
  rw [mul_comm _ (Real.sqrt _)]
  exact (lowMassAlive_weighted_le_moment t hR entry cap m).trans
    ((lowMassKilledMoment_le_exp t hR hentry hm hsmall).trans
      (mul_le_mul_of_nonneg_left (lowMassKilledMoment_entry_le t hR entry cap) (Real.exp_pos _).le))

/-- The squared-frequency sum over the canonical monopole menu in one round. -/
def lowMassRoundExposure (d : Mesh) (R : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (jMax d R), massLevel d R (j + 1) ^ 2

theorem lowMassPortExposure_round (r : Fin t.rounds) :
    (∑ i : Fin t.slots, lowMassPortExposure t (thermalRoundPort t r i)) =
      lowMassRoundExposure d R := by
  let f (i : ModeIndex) (j : ℕ) := if i = monopole then massLevel d R (j + 1) ^ 2 else 0
  calc
    _ = ∑ i : Fin t.slots, f (t.line i) (t.j i - 1) := by
      apply Finset.sum_congr rfl
      intro i _
      have hj : 1 ≤ t.j i := (t.whole.1 (Set.mem_univ i)).2.1
      simp only [lowMassPortExposure, Schedule.lineAt, Schedule.freq, thermalRoundPort_index, f,
        Nat.sub_add_cancel hj]
    _ = _ := by
      rw [thermalSlots_sum]
      simp only [f, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
        d.positive.1.1, ite_true, lowMassRoundExposure]

theorem lowMassExposure_rounds {r m : ℕ} (hm : m ≤ t.rounds) :
    lowMassExposure t (t.slots * r) (t.slots * m) =
      ((m - r : ℕ) : ℝ) * lowMassRoundExposure d R := by
  let e : Fin t.rounds × Fin t.slots ≃ t.Port :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm t.rounds t.slots))
  have hflags (k : Fin t.rounds) (i : Fin t.slots) :
      t.slots * r ≤ (thermalRoundPort t k i).val ∧
        (thermalRoundPort t k i).val < t.slots * m ↔ r ≤ k.val ∧ k.val < m := by
    have hv₂ : (thermalRoundPort t k i).val < t.slots * (k.val + 1) := by
      rw [thermalRoundPort_val, Nat.mul_succ]
      have hi := i.isLt
      omega
    have hv₁ : t.slots * k.val ≤ (thermalRoundPort t k i).val := by
      rw [thermalRoundPort_val]
      omega
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · by_contra hn
        exact (hv₂.trans_le (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt (Nat.lt_of_not_ge hn)))).not_ge h.1
      · by_contra hn
        exact h.2.not_ge ((Nat.mul_le_mul_left _ (Nat.le_of_not_gt hn)).trans hv₁)
    · intro h
      exact ⟨(Nat.mul_le_mul_left _ h.1).trans hv₁,
        hv₂.trans_le (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt h.2))⟩
  unfold lowMassExposure
  rw [← e.sum_comp, Fintype.sum_prod_type]
  change (∑ k : Fin t.rounds, ∑ i : Fin t.slots,
    if t.slots * r ≤ (thermalRoundPort t k i).val ∧
      (thermalRoundPort t k i).val < t.slots * m then
      lowMassPortExposure t (thermalRoundPort t k i) else 0) = _
  simp only [hflags, Finset.sum_ite_irrel, Finset.sum_const_zero, lowMassPortExposure_round]
  rw [Fin.sum_univ_eq_sum_range (fun k => if r ≤ k ∧ k < m then lowMassRoundExposure d R else 0)]
  rw [← Finset.sum_filter]
  have hf : (Finset.range t.rounds).filter (fun k => r ≤ k ∧ k < m) = Finset.Ico r m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact ⟨And.right, fun h => ⟨h.2.trans_le hm, h⟩⟩
  rw [hf, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]

theorem lowMassRoundExposure_eq (d : Mesh) (R : ℝ) :
    let J := (jMax d R : ℝ)
    lowMassRoundExposure d R = gap d R ^ 2 * (J * (J + 1) * (2 * J + 1) / 6) := by
  have h (n : ℕ) :
      (∑ j ∈ Finset.range n, ((j : ℝ) + 1) ^ 2) =
        (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) / 6 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ]
      ring
  dsimp only [lowMassRoundExposure]
  simp only [massLevel, Nat.cast_add, Nat.cast_one, mul_pow, ← Finset.sum_mul, h]
  ring

/-- A cap checked against the maximum canonical frequency suffices for all
ports in these complete rounds. The survival bound keeps the initial cutoff
probability as a factor. -/
theorem lowMassAlive_completeRounds_le_exp (hR : 0 < R) {r m cap : ℕ}
    (hr : r ≤ m) (hm : m ≤ t.rounds)
    (hsmall : massLevel d R cap * massLevel d R (jMax d R) ≤ 1 / 4 ∧
      2 * (massLevel d R cap * massLevel d R (jMax d R)) ≤
        min (Real.log 2 / d.rate) (1 / (2 * d.rate))) :
    pathEventWeight t (fun π => prior t π (t.slots * r) ≤ cap ∧
      1 < D d R (prior t π (t.slots * m))) ≤
      (Real.exp (-(lowMassContractionRate d * (((m - r : ℕ) : ℝ) * lowMassRoundExposure d R))) *
        (massLevel d R cap * pathEventWeight t (fun π => prior t π (t.slots * r) ≤ cap))) /
        Real.sqrt (Real.log 2 / d.rate) := by
  rw [← lowMassExposure_rounds t hm]
  apply lowMassAlive_event_le_exp t hR (Nat.mul_le_mul_left _ hr) (Nat.mul_le_mul_left _ hm)
  intro u _ _ _
  have hj : t.freq u ≤ jMax d R := (t.whole.1 (Set.mem_univ (t.index u))).2.2
  have hcap : 0 ≤ massLevel d R cap :=
    mul_nonneg (Nat.cast_nonneg _) (div_pos d.positive.2.1 hR).le
  have hprod := mul_le_mul_of_nonneg_left (massLevel_mono_atRadius d hR hj) hcap
  exact ⟨hprod.trans hsmall.1, (mul_le_mul_of_nonneg_left hprod (by norm_num)).trans hsmall.2⟩

end QG.Scalar.Records
