import QG.Scalar.BlackHoles.Records.Histories.LowMassContraction

/-! First passage below half the entry cap using the available monopole band. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- One-step finite conditioning under the full path law. The factor f
has to be determined before this port. -/
private theorem halving_fullProbability_contact_expectation (hR : 0 < R) (u : t.Port)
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

/-- While both the half-cap and dimensional conditions hold, there has
been no passage below the cap window and no entry into dimension one. -/
def lowMassHalvingAlive (d : Mesh) (R : ℝ) (cap s : ℕ) : Prop :=
  massLevel d R cap / 2 ≤ massLevel d R s ∧ 1 < D d R s

/-- Energy killed when either of the two first-passage conditions holds. -/
def lowMassHalvingEnergy (d : Mesh) (R : ℝ) (cap s : ℕ) : ℝ :=
  if lowMassHalvingAlive d R cap s then massLevel d R s else 0

/-- The threshold on Eω supplying both finite contact smallness conditions. -/
def lowMassHalvingThreshold (d : Mesh) : ℝ :=
  min (1 / 4) (min (Real.log 2 / d.rate) (1 / (2 * d.rate)) / 2)

private theorem lowMassHalvingThreshold_pos (d : Mesh) : 0 < lowMassHalvingThreshold d := by
  have hr := d.positive.2.2.2.2.2.1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold lowMassHalvingThreshold
  positivity

private theorem halving_massLevel_nonneg (d : Mesh) {R : ℝ} (hR : 0 < R) (s : ℕ) :
    0 ≤ massLevel d R s := mul_nonneg (Nat.cast_nonneg _) (div_pos d.positive.2.1 hR).le

private theorem halving_massLevel_mono (d : Mesh) {R : ℝ} (hR : 0 < R) :
    Monotone (massLevel d R) := fun _ _ h =>
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (div_pos d.positive.2.1 hR).le

private theorem halvingAlive_mono (d : Mesh) {R : ℝ} (hR : 0 < R) {cap a b : ℕ}
    (hab : a ≤ b) (ha : lowMassHalvingAlive d R cap a) :
    lowMassHalvingAlive d R cap b :=
  ⟨ha.1.trans (halving_massLevel_mono d hR hab), ha.2.trans_le (dimension_mono d hR hab)⟩

private theorem lowMassHalvingEnergy_mono (d : Mesh) {R : ℝ} (hR : 0 < R) (cap : ℕ) :
    Monotone (lowMassHalvingEnergy d R cap) := by
  intro a b hab
  unfold lowMassHalvingEnergy
  by_cases ha : lowMassHalvingAlive d R cap a
  · rw [ite_eq_left ha, ite_eq_left (halvingAlive_mono d hR hab ha)]
    exact halving_massLevel_mono d hR hab
  · simp only [ite_eq_right ha]
    split
    · exact halving_massLevel_nonneg d hR b
    · rfl

private theorem lowMassHalvingEnergy_le (d : Mesh) {R : ℝ} (hR : 0 < R) (cap s : ℕ) :
    lowMassHalvingEnergy d R cap s ≤ lowMassKilledEnergy d R s := by
  unfold lowMassHalvingEnergy lowMassKilledEnergy
  by_cases h : lowMassHalvingAlive d R cap s
  · rw [ite_eq_left h, ite_eq_left h.2]
  · rw [ite_eq_right h]
    split
    · exact halving_massLevel_nonneg d hR s
    · rfl

/-- Conditional contraction uses only monopole frequencies at or below the
band cutoff. The killed energy is nonincreasing at all other ports. -/
def lowMassHalvingPortExposure (band : ℕ) (u : t.Port) : ℝ :=
  if t.freq u ≤ band then lowMassPortExposure t u else 0

theorem lowMassHalvingEnergy_contact_le (hR : 0 < R) (u : t.Port) {s cap band : ℕ}
    (hs : s ≤ s₀) (hcap : s ≤ cap)
    (hband : massLevel d R cap * massLevel d R band ≤ lowMassHalvingThreshold d) :
    (∑ k : Fin (s₀ + 1), contactLaw t u s k.val *
      lowMassHalvingEnergy d R cap (s - k.val * t.freq u)) ≤
      Real.exp (-(lowMassContractionRate d * lowMassHalvingPortExposure t band u)) *
        lowMassHalvingEnergy d R cap s := by
  let p (k : Fin (s₀ + 1)) := contactLaw t u s k.val
  let U := lowMassHalvingEnergy d R cap
  have hdecr : (∑ k, p k * U (s - k.val * t.freq u)) ≤ U s := by
    calc
      _ ≤ ∑ k, p k * U s := Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (lowMassHalvingEnergy_mono d hR cap (Nat.sub_le _ _))
          (contactLaw_nonneg t hR u _ _)
      _ = _ := by rw [← Finset.sum_mul, show (∑ k, p k) = 1 from contactLaw_sum t hR u hs, one_mul]
  by_cases halive : lowMassHalvingAlive d R cap s
  · by_cases hu : t.freq u ≤ band
    · have hprod : massLevel d R s * massLevel d R (t.freq u) ≤ lowMassHalvingThreshold d :=
        (mul_le_mul (halving_massLevel_mono d hR hcap) (halving_massLevel_mono d hR hu)
          (halving_massLevel_nonneg d hR _) (halving_massLevel_nonneg d hR _)).trans hband
      have hsmall : massLevel d R s * massLevel d R (t.freq u) ≤ 1 / 4 ∧
          2 * (massLevel d R s * massLevel d R (t.freq u)) ≤
            min (Real.log 2 / d.rate) (1 / (2 * d.rate)) := by
        refine ⟨hprod.trans (min_le_left _ _), ?_⟩
        have h' := hprod.trans (min_le_right _ _)
        linarith only [h']
      calc
        _ ≤ ∑ k, p k * lowMassKilledEnergy d R (s - k.val * t.freq u) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
            (lowMassHalvingEnergy_le d hR cap _) (contactLaw_nonneg t hR u _ _)
        _ ≤ _ := by
          simp only [lowMassHalvingPortExposure, ite_eq_left hu, lowMassHalvingEnergy, ite_eq_left halive]
          simpa only [lowMassKilledEnergy, ite_eq_left halive.2] using
            lowMassKilledEnergy_contact_le t hR u hs (fun _ => hsmall)
    · simpa only [lowMassHalvingPortExposure, ite_eq_right hu, mul_zero,
        neg_zero, Real.exp_zero, one_mul] using hdecr
  · have hzero : U s = 0 := ite_eq_right halive
    change (∑ k, p k * U (s - k.val * t.freq u)) ≤ _ * U s
    rw [hzero, mul_zero]
    exact hdecr.trans_eq hzero

/-- Killed half-cap first moment on the fixed entry-cutoff event. -/
def lowMassHalvingMoment (entry cap m : ℕ) : ℝ :=
  ∑ π : Path t, Driven.probability t π *
    (if prior t π entry ≤ cap then lowMassHalvingEnergy d R cap (prior t π m) else 0)

private theorem lowMassHalvingMoment_step (hR : 0 < R) {entry cap band : ℕ} (u : t.Port)
    (hentry : entry ≤ u.val)
    (hband : massLevel d R cap * massLevel d R band ≤ lowMassHalvingThreshold d) :
    lowMassHalvingMoment t entry cap (u.val + 1) ≤
      Real.exp (-(lowMassContractionRate d * lowMassHalvingPortExposure t band u)) *
        lowMassHalvingMoment t entry cap u.val := by
  let χ (π : Path t) := if prior t π entry ≤ cap then (1 : ℝ) else 0
  let G (s : ℕ) (k : Fin (s₀ + 1)) := lowMassHalvingEnergy d R cap (s - k.val * t.freq u)
  have hχ (π π' : Path t) (hp : ∀ j : t.Port, j.val < u.val → π j = π' j) : χ π = χ π' := by
    dsimp only [χ]
    rw [prior_eq_of_prefix_agrees t (fun j hj => hp j (hj.trans_le hentry))]
  have htest (π : Path t) (m : ℕ) :
      (if prior t π entry ≤ cap then lowMassHalvingEnergy d R cap (prior t π m) else 0) =
        χ π * lowMassHalvingEnergy d R cap (prior t π m) := by
    by_cases he : prior t π entry ≤ cap <;> simp [χ, he]
  simp only [lowMassHalvingMoment, htest]
  have he := halving_fullProbability_contact_expectation t hR u χ hχ G
  simp only [G, ← prior_succ t] at he
  rw [he, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro π _
  by_cases he' : prior t π entry ≤ cap
  · have hcap : prior t π u.val ≤ cap := (prior_antitone t π hentry).trans he'
    have hh := mul_le_mul_of_nonneg_left
      (lowMassHalvingEnergy_contact_le t hR u (Nat.sub_le _ _) hcap hband) (path_probability_nonneg t hR π)
    simp only [χ, ite_eq_left he', one_mul]
    rw [mul_left_comm (Real.exp _) (Driven.probability t π)]
    exact hh
  · simp only [χ, ite_eq_right he', zero_mul, mul_zero, le_rfl]

/-- Total monopole exposure within the specified consecutive prefix interval. -/
def lowMassHalvingExposure (band entry m : ℕ) : ℝ :=
  ∑ u : t.Port, if entry ≤ u.val ∧ u.val < m then lowMassHalvingPortExposure t band u else 0

private theorem lowMassHalvingExposure_succ {band entry : ℕ} (u : t.Port) (he : entry ≤ u.val) :
    lowMassHalvingExposure t band entry (u.val + 1) =
      lowMassHalvingExposure t band entry u.val + lowMassHalvingPortExposure t band u := by
  have h (j : t.Port) :
      (if entry ≤ j.val ∧ j.val < u.val + 1 then lowMassHalvingPortExposure t band j else 0) =
        (if entry ≤ j.val ∧ j.val < u.val then lowMassHalvingPortExposure t band j else 0) +
        (if j = u then lowMassHalvingPortExposure t band j else 0) := by
    by_cases hj : j = u
    · subst j
      simp [he]
    · have hn : j.val ≠ u.val := fun h => hj (Fin.ext h)
      simp only [hj, ite_false, add_zero, show j.val < u.val + 1 ↔ j.val < u.val by omega]
  simp only [lowMassHalvingExposure, h, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- Iterate the contact contraction through any physical prefix interval.
The exponent is the sum of the actual monopole frequencies squared. -/
theorem lowMassHalvingMoment_le_exp (hR : 0 < R) {entry cap m band : ℕ}
    (hentry : entry ≤ m) (hm : m ≤ t.slots * t.rounds)
    (hband : massLevel d R cap * massLevel d R band ≤ lowMassHalvingThreshold d) :
    lowMassHalvingMoment t entry cap m ≤
      Real.exp (-(lowMassContractionRate d * lowMassHalvingExposure t band entry m)) *
        lowMassHalvingMoment t entry cap entry := by
  induction m with
  | zero =>
    have he : entry = 0 := Nat.eq_zero_of_le_zero hentry
    subst entry
    simp [lowMassHalvingExposure]
  | succ m ih =>
    by_cases hlast : entry = m + 1
    · subst entry
      have hz : lowMassHalvingExposure t band (m + 1) (m + 1) = 0 :=
        Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => h.2.not_ge h.1)
      simp [hz]
    · have he : entry ≤ m := by omega
      let u : t.Port := ⟨m, hm⟩
      have hlocal := lowMassHalvingMoment_step t hR u he hband
      have hprev := ih he (Nat.le_of_succ_le hm)
      change lowMassHalvingMoment t entry cap (u.val + 1) ≤ _
      calc
        _ ≤ Real.exp (-(lowMassContractionRate d * lowMassHalvingPortExposure t band u)) *
            lowMassHalvingMoment t entry cap u.val := hlocal
        _ ≤ Real.exp (-(lowMassContractionRate d * lowMassHalvingPortExposure t band u)) *
            (Real.exp (-(lowMassContractionRate d * lowMassHalvingExposure t band entry u.val)) *
              lowMassHalvingMoment t entry cap entry) :=
          mul_le_mul_of_nonneg_left hprev (Real.exp_pos _).le
        _ = _ := by
          change _ = Real.exp (-(lowMassContractionRate d * lowMassHalvingExposure t band entry (u.val+1))) * _
          rw [lowMassHalvingExposure_succ t u he, mul_add, neg_add, Real.exp_add]
          ring

/-- First passage before any chosen prefix. The original upper-cutoff event
remains a factor in the bound. -/
theorem lowMassHalving_event_le_exp (hR : 0 < R) {entry cap m band : ℕ}
    (hcap : 0 < cap) (hentry : entry ≤ m) (hm : m ≤ t.slots * t.rounds)
    (hband : massLevel d R cap * massLevel d R band ≤ lowMassHalvingThreshold d) :
    pathEventWeight t (fun π => prior t π entry ≤ cap ∧ lowMassHalvingAlive d R cap (prior t π m)) ≤
      2 * Real.exp (-(lowMassContractionRate d * lowMassHalvingExposure t band entry m)) *
        pathEventWeight t (fun π => prior t π entry ≤ cap) := by
  let E := massLevel d R cap
  let a := Real.exp (-(lowMassContractionRate d * lowMassHalvingExposure t band entry m))
  let W := pathEventWeight t (fun π => prior t π entry ≤ cap)
  have hprice : E / 2 *
      pathEventWeight t (fun π => prior t π entry ≤ cap ∧ lowMassHalvingAlive d R cap (prior t π m)) ≤
      lowMassHalvingMoment t entry cap m := by
    unfold pathEventWeight lowMassHalvingMoment
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro π _
    by_cases he : prior t π entry ≤ cap
    · by_cases ha : lowMassHalvingAlive d R cap (prior t π m)
      · simp only [he, ha, true_and, ite_true, lowMassHalvingEnergy]
        exact (mul_le_mul_of_nonneg_right ha.1 (path_probability_nonneg t hR π)).trans_eq (mul_comm _ _)
      · simp [he, ha, lowMassHalvingEnergy]
    · simp [he]
  have hcompare : lowMassHalvingMoment t entry cap entry ≤ lowMassKilledMoment t entry cap entry := by
    unfold lowMassHalvingMoment lowMassKilledMoment
    apply Finset.sum_le_sum
    intro π _
    apply mul_le_mul_of_nonneg_left _ (path_probability_nonneg t hR π)
    split
    · exact lowMassHalvingEnergy_le d hR cap _
    · rfl
  have hinit : lowMassHalvingMoment t entry cap entry ≤ E * W :=
    hcompare.trans (lowMassKilledMoment_entry_le t hR entry cap)
  have hE : 0 < E / 2 :=
    half_pos (mul_pos (Nat.cast_pos.mpr hcap) (div_pos d.positive.2.1 hR))
  change _ ≤ 2 * a * W
  apply (mul_le_mul_iff_right₀ hE).mp
  calc
    _ ≤ lowMassHalvingMoment t entry cap m := hprice
    _ ≤ a * lowMassHalvingMoment t entry cap entry :=
      lowMassHalvingMoment_le_exp t hR hentry hm hband
    _ ≤ a * (E * W) := mul_le_mul_of_nonneg_left hinit (Real.exp_pos _).le
    _ = _ := by ring

/-- Squared physical frequencies of the retained monopole band in one round. -/
def lowMassHalvingRoundExposure (d : Mesh) (R : ℝ) (band : ℕ) : ℝ :=
  ∑ j ∈ Finset.range band, massLevel d R (j + 1) ^ 2

theorem lowMassHalvingPortExposure_round {band : ℕ} (hband : band ≤ jMax d R) (r : Fin t.rounds) :
    (∑ i : Fin t.slots, lowMassHalvingPortExposure t band (thermalRoundPort t r i)) =
      lowMassHalvingRoundExposure d R band := by
  let f (i : ModeIndex) (j : ℕ) := if i = monopole then
    (if j + 1 ≤ band then massLevel d R (j + 1) ^ 2 else 0) else 0
  calc
    _ = ∑ i : Fin t.slots, f (t.line i) (t.j i - 1) := by
      apply Finset.sum_congr rfl
      intro i _
      have hj : 1 ≤ t.j i := (t.whole.1 (Set.mem_univ i)).2.1
      simp only [lowMassHalvingPortExposure, lowMassPortExposure, Schedule.lineAt, Schedule.freq,
        thermalRoundPort_index, f, Nat.sub_add_cancel hj]
      by_cases h : t.line i = monopole <;> simp [h]
    _ = _ := by
      rw [thermalSlots_sum]
      simp only [f, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
        d.positive.1.1, ite_true, lowMassHalvingRoundExposure]
      rw [← Finset.sum_filter]
      have hf : (Finset.range (jMax d R)).filter (fun (j : ℕ) => j + 1 ≤ band) =
          Finset.range band := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hf]

theorem lowMassHalvingExposure_rounds {r m band : ℕ} (hm : m ≤ t.rounds)
    (hband : band ≤ jMax d R) :
    lowMassHalvingExposure t band (t.slots * r) (t.slots * m) =
      ((m - r : ℕ) : ℝ) * lowMassHalvingRoundExposure d R band := by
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
  unfold lowMassHalvingExposure
  rw [← e.sum_comp, Fintype.sum_prod_type]
  change (∑ k : Fin t.rounds, ∑ i : Fin t.slots,
    if t.slots * r ≤ (thermalRoundPort t k i).val ∧
      (thermalRoundPort t k i).val < t.slots * m then
      lowMassHalvingPortExposure t band (thermalRoundPort t k i) else 0) = _
  simp only [hflags, Finset.sum_ite_irrel, Finset.sum_const_zero, lowMassHalvingPortExposure_round t hband]
  rw [Fin.sum_univ_eq_sum_range (fun k => if r ≤ k ∧ k < m then lowMassHalvingRoundExposure d R band else 0)]
  rw [← Finset.sum_filter]
  have hf : (Finset.range t.rounds).filter (fun k => r ≤ k ∧ k < m) = Finset.Ico r m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact ⟨And.right, fun h => ⟨h.2.trans_le hm, h⟩⟩
  rw [hf, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]

theorem lowMassHalvingRoundExposure_eq (d : Mesh) (R : ℝ) (band : ℕ) :
    lowMassHalvingRoundExposure d R band =
      gap d R ^ 2 * ∑ j ∈ Finset.range band, ((j : ℝ) + 1) ^ 2 := by
  simp only [lowMassHalvingRoundExposure, massLevel, Nat.cast_add, Nat.cast_one, mul_pow,
    ← Finset.sum_mul, mul_comm]

/-- All retained ports from round r to m contribute their squared frequencies.
The probability of no passage by m is bounded by twice the exponential factor
even when eligibility at r is itself random. -/
theorem lowMassHalving_completeRounds_le_exp (hR : 0 < R) {r m cap band : ℕ}
    (hcap : 0 < cap) (hr : r ≤ m) (hm : m ≤ t.rounds) (hj : band ≤ jMax d R)
    (hband : massLevel d R cap * massLevel d R band ≤ lowMassHalvingThreshold d) :
    pathEventWeight t (fun π => prior t π (t.slots * r) ≤ cap ∧
      lowMassHalvingAlive d R cap (prior t π (t.slots * m))) ≤
      2 * Real.exp (-(lowMassContractionRate d * ((m - r : ℕ) : ℝ) * gap d R ^ 2 *
        ∑ j ∈ Finset.range band, ((j : ℝ) + 1) ^ 2)) := by
  have hW : pathEventWeight t (fun π => prior t π (t.slots * r) ≤ cap) ≤ 1 := by
    unfold pathEventWeight
    rw [← path_probability_sum t hR]
    exact Finset.sum_le_sum fun π _ => by
      split
      · rfl
      · exact path_probability_nonneg t hR π
  have h := lowMassHalving_event_le_exp t hR hcap
    (Nat.mul_le_mul_left _ hr) (Nat.mul_le_mul_left _ hm) hband
  rw [lowMassHalvingExposure_rounds t hm hj, lowMassHalvingRoundExposure_eq] at h
  refine h.trans ?_
  calc
    _ ≤ 2 * Real.exp (-(lowMassContractionRate d *
          (((m - r : ℕ) : ℝ) * (gap d R ^ 2 * ∑ j ∈ Finset.range band, ((j : ℝ) + 1) ^ 2)))) * 1 :=
      mul_le_mul_of_nonneg_left hW (mul_nonneg (by norm_num) (Real.exp_pos _).le)
    _ = _ := by simp only [mul_one, mul_assoc]

/-- Largest canonical frequency for which the proposed normalized cap
guarantees the two small-product inequalities. -/
def lowMassHalvingBand (d : Mesh) (R x : ℝ) : ℕ :=
  min (jMax d R) ⌊lowMassHalvingThreshold d / (d.δ * x)⌋₊

theorem lowMassHalvingBand_le_jMax (d : Mesh) (R x : ℝ) :
    lowMassHalvingBand d R x ≤ jMax d R := min_le_left _ _

theorem lowMassHalvingBand_smallProduct (d : Mesh) {R : ℝ} (hR : 0 < R) {cap : ℕ}
    (hcap : 0 < cap) :
    let x := massLevel d R cap / R
    massLevel d R cap * massLevel d R (lowMassHalvingBand d R x) ≤ lowMassHalvingThreshold d := by
  let x := massLevel d R cap / R
  let J := lowMassHalvingBand d R x
  have hδ := d.positive.2.1
  have hx : 0 < x := div_pos (mul_pos (Nat.cast_pos.mpr hcap) (div_pos hδ hR)) hR
  have hz : 0 < d.δ * x := mul_pos hδ hx
  have hJ : (J : ℝ) ≤ lowMassHalvingThreshold d / (d.δ * x) :=
    (Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (div_nonneg (lowMassHalvingThreshold_pos d).le hz.le))
  change massLevel d R cap * massLevel d R J ≤ _
  have he : massLevel d R cap * massLevel d R J = (J : ℝ) * (d.δ * x) := by
    dsimp only [x, massLevel, gap]
    ring
  rw [he]
  exact (le_div_iff₀ hz).mp hJ

theorem lowMassHalvingBand_pos (d : Mesh) {R x : ℝ} (hx : 0 < x) (hj : 1 ≤ jMax d R)
    (hcap : d.δ * x ≤ lowMassHalvingThreshold d) : 0 < lowMassHalvingBand d R x := by
  have hz := mul_pos d.positive.2.1 hx
  apply lt_min hj
  have h : 1 ≤ lowMassHalvingThreshold d / (d.δ * x) := (le_div_iff₀ hz).mpr (by simpa using hcap)
  exact Nat.le_floor (n := 1) (by simpa only [Nat.cast_one] using h)

/-- By monotonicity, survival at the endpoint is equivalent to survival
at every prefix in the specified interval. -/
theorem lowMassHalvingAlive_iff_all_prefixes (hR : 0 < R) (π : Path t)
    {entry m cap : ℕ} (hentry : entry ≤ m) :
    lowMassHalvingAlive d R cap (prior t π m) ↔
      ∀ n, entry ≤ n → n ≤ m → lowMassHalvingAlive d R cap (prior t π n) := by
  exact ⟨fun h _ _ hn => halvingAlive_mono d hR (prior_antitone t π hn) h,
    fun h => h m hentry le_rfl⟩

/-- Canonical cap-to-half passage suitable for iteration over integer caps.
A surviving level above the next integer cap is charged even when it
has already lost part of its energy in the incoming round. -/
theorem lowMassHalving_nextCap_failure_le_exp (hR : 0 < R) {r m cap : ℕ}
    (hcap : 0 < cap) (hr : r ≤ m) (hm : m ≤ t.rounds) :
    let band := lowMassHalvingBand d R (massLevel d R cap / R)
    pathEventWeight t (fun π => prior t π (t.slots * r) ≤ cap ∧
      cap / 2 < prior t π (t.slots * m) ∧ 1 < D d R (prior t π (t.slots * m))) ≤
      2 * Real.exp (-(lowMassContractionRate d * ((m - r : ℕ) : ℝ) * gap d R ^ 2 *
        ∑ j ∈ Finset.range band, ((j : ℝ) + 1) ^ 2)) := by
  dsimp only
  have hcompare : pathEventWeight t (fun π => prior t π (t.slots * r) ≤ cap ∧
      cap / 2 < prior t π (t.slots * m) ∧ 1 < D d R (prior t π (t.slots * m))) ≤
      pathEventWeight t (fun π => prior t π (t.slots * r) ≤ cap ∧
        lowMassHalvingAlive d R cap (prior t π (t.slots * m))) := by
    unfold pathEventWeight
    apply Finset.sum_le_sum
    intro π _
    split_ifs with h₁ h₂ h₂
    · rfl
    · exfalso
      apply h₂
      refine ⟨h₁.1, ?_, h₁.2.2⟩
      have hNat : cap ≤ 2 * prior t π (t.slots * m) := by have := h₁.2.1; omega
      have hRcast : (cap : ℝ) ≤ 2 * (prior t π (t.slots * m) : ℝ) := by exact_mod_cast hNat
      have hmass := mul_le_mul_of_nonneg_right hRcast (div_pos d.positive.2.1 hR).le
      unfold massLevel gap
      nlinarith only [hmass]
    · exact path_probability_nonneg t hR π
    · rfl
  exact hcompare.trans (lowMassHalving_completeRounds_le_exp t hR hcap hr hm
    (lowMassHalvingBand_le_jMax d R _) (lowMassHalvingBand_smallProduct d hR hcap))

end QG.Scalar.Records
