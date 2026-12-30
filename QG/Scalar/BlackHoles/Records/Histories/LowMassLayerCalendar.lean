import QG.Scalar.BlackHoles.Records.Histories.LowMassManySuccess
import Mathlib.Data.Nat.Log

/-! Deterministic dyadic caps and rounded budgets for the remaining drive. -/

noncomputable section
open Filter
open scoped Classical Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven

def lowMassCalendarCap (initialCap k : ℕ) : ℕ := initialCap / 2 ^ k

@[simp] theorem lowMassCalendarCap_zero (initialCap : ℕ) :
    lowMassCalendarCap initialCap 0 = initialCap := by simp [lowMassCalendarCap]

theorem lowMassCalendarCap_succ (initialCap k : ℕ) :
    lowMassCalendarCap initialCap (k + 1) = lowMassCalendarCap initialCap k / 2 := by
  rw [lowMassCalendarCap, pow_succ, ← Nat.div_div_eq_div_mul, lowMassCalendarCap]

def lowMassCalendarLength (initialCap : ℕ) : ℕ := Nat.log 2 initialCap + 1

theorem lowMassCalendarCap_end (initialCap : ℕ) :
    lowMassCalendarCap initialCap (lowMassCalendarLength initialCap) = 0 :=
  Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by decide) initialCap)

theorem lowMassCalendarCap_le (initialCap k : ℕ) :
    lowMassCalendarCap initialCap k ≤ initialCap := Nat.div_le_self _ _

def lowMassCalendarFloor (d : Mesh) : ℝ := Real.sqrt (Real.log 2 / d.rate)

theorem lowMassCalendarFloor_pos (d : Mesh) : 0 < lowMassCalendarFloor d :=
  Real.sqrt_pos_of_pos (div_pos (Real.log_pos (by norm_num)) d.positive.2.2.2.2.2.1)

theorem lowMassCalendarFloor_le (d : Mesh) {R : ℝ} (hR : 0 < R) {s : ℕ}
    (hD : 1 < D d R s) : lowMassCalendarFloor d ≤ massLevel d R s := by
  unfold lowMassCalendarFloor
  exact Real.sqrt_le_iff.mpr
    ⟨mul_nonneg (Nat.cast_nonneg _) (div_pos d.positive.2.1 hR).le,
      massLevel_sq_ge_of_one_lt_dimension d hD⟩

def lowMassCalendarSaturation (d : Mesh) (R : ℝ) : ℕ :=
  ⌈lowMassCalendarFloor d / gap d R⌉₊

/-- The saturated exchange needs at most this many rounds from any
dimension-one level. -/
theorem lowMassCalendarSaturation_ge_level (d : Mesh) {R : ℝ} (hR : 0 < R) {s : ℕ}
    (hD : D d R s = 1) : s ≤ lowMassCalendarSaturation d R := by
  have hg : 0 < gap d R := div_pos d.positive.2.1 hR
  have hr := d.positive.2.2.2.2.2.1
  have h₁ : Real.exp (d.rate * massLevel d R s ^ 2) < 2 := by
    have hh := Nat.lt_floor_add_one (Real.exp (d.rate * massLevel d R s ^ 2))
    change Real.exp (d.rate * massLevel d R s ^ 2) < (D d R s : ℝ) + 1 at hh
    simpa only [hD, Nat.cast_one, one_add_one_eq_two] using hh
  have h₂ := Real.log_lt_log (Real.exp_pos _) h₁
  rw [Real.log_exp] at h₂
  have hs : massLevel d R s ^ 2 ≤ Real.log 2 / d.rate := by
    rw [le_div_iff₀ hr, mul_comm]
    exact h₂.le
  have hm : massLevel d R s ≤ lowMassCalendarFloor d :=
    (Real.le_sqrt (mul_nonneg (Nat.cast_nonneg _) hg.le)
      (div_nonneg (Real.log_pos (by norm_num)).le hr.le)).mpr hs
  exact_mod_cast ((le_div_iff₀ hg).mpr hm).trans
    (Nat.le_ceil (lowMassCalendarFloor d / gap d R))

theorem lowMassCalendarSaturation_le (d : Mesh) {R : ℝ} (hR : 0 < R) :
    (lowMassCalendarSaturation d R : ℝ) ≤ lowMassCalendarFloor d / d.δ * R + 1 := by
  have hpos : 0 ≤ lowMassCalendarFloor d / gap d R :=
    div_nonneg (lowMassCalendarFloor_pos d).le (div_pos d.positive.2.1 hR).le
  exact (Nat.ceil_lt_add_one hpos).le.trans_eq (by rw [gap, div_div_eq_mul_div, div_mul_eq_mul_div])

def lowMassCalendarOctaveCount (d : Mesh) (R z : ℝ) (cap : ℕ) : ℕ :=
  let q := z / (massLevel d R cap * gap d R)
  ⌊2 * q⌋₊ + 1 - ⌈q⌉₊

def lowMassCalendarTerminalCount (d : Mesh) (R : ℝ) : ℕ :=
  jMax d R + 1 - max 1 ((jMax d R + 1) / 2)

def lowMassCalendarOctaveTrials (d : Mesh) (R z L : ℝ) (cap : ℕ) : ℝ :=
  4 / lowMassOctaveSuccessFloor d (z / 2) (2 * z) * (massLevel d R cap ^ 2 / (2 * z) + L)

def lowMassCalendarTerminalTrials (d : Mesh) (R z c L : ℝ) (cap : ℕ) : ℝ :=
  let Ω := massLevel d R (jMax d R)
  4 / lowMassManySuccessRate d c (2 * z) * (1 / Ω ^ 2 + L / (massLevel d R cap * Ω))

/-- The extra full rounds for one cap. Dimension-one caps require no
further halving rounds. -/
def lowMassCalendarAllowance (d : Mesh) (R z c L : ℝ) (cap : ℕ) : ℕ :=
  if 1 < D d R cap then
    if 2 * z ≤ massLevel d R cap * massLevel d R (jMax d R) then
      ⌈lowMassCalendarOctaveTrials d R z L cap / lowMassCalendarOctaveCount d R z cap⌉₊
    else
      ⌈lowMassCalendarTerminalTrials d R z c L cap / lowMassCalendarTerminalCount d R⌉₊
  else 0

def lowMassCalendarRound (d : Mesh) (R z c L : ℝ) (initialCap entry k : ℕ) : ℕ :=
  entry + ∑ i ∈ Finset.range k, lowMassCalendarAllowance d R z c L (lowMassCalendarCap initialCap i)

@[simp] theorem lowMassCalendarRound_zero (d : Mesh) (R z c L : ℝ) (initialCap entry : ℕ) :
    lowMassCalendarRound d R z c L initialCap entry 0 = entry := by simp [lowMassCalendarRound]

theorem lowMassCalendarRound_succ (d : Mesh) (R z c L : ℝ) (initialCap entry k : ℕ) :
    lowMassCalendarRound d R z c L initialCap entry (k + 1) =
      lowMassCalendarRound d R z c L initialCap entry k +
        lowMassCalendarAllowance d R z c L (lowMassCalendarCap initialCap k) := by
  simp only [lowMassCalendarRound, Finset.sum_range_succ, Nat.add_assoc]

theorem lowMassCalendarRound_mono (d : Mesh) (R z c L : ℝ) (initialCap entry : ℕ) :
    Monotone (lowMassCalendarRound d R z c L initialCap entry) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [lowMassCalendarRound_succ]
  exact Nat.le_add_right _ _

theorem lowMassCalendarOctaveCount_ge (d : Mesh) {R z : ℝ} (hR : 0 < R)
    {cap : ℕ} (hcap : 0 < cap) (hmesh : 2 * (massLevel d R cap * gap d R) ≤ z) :
    z / (2 * (massLevel d R cap * gap d R)) ≤ (lowMassCalendarOctaveCount d R z cap : ℝ) := by
  have hg : 0 < gap d R := div_pos d.positive.2.1 hR
  have hden := mul_pos (mul_pos (Nat.cast_pos.mpr hcap) hg) hg
  rw [mul_comm (2 : ℝ), div_mul_eq_div_div]
  exact lowMassOctave_roundSlots_ge ((le_div_iff₀ hden).mpr hmesh)

theorem lowMassCalendarTerminalCount_ge (d : Mesh) {R : ℝ} (hj : 1 ≤ jMax d R) :
    (jMax d R : ℝ) / 2 ≤ (lowMassCalendarTerminalCount d R : ℝ) := by
  unfold lowMassCalendarTerminalCount
  have he : jMax d R ≤ 2 * (jMax d R + 1 - max 1 ((jMax d R + 1) / 2)) := by omega
  have hr : (jMax d R : ℝ) ≤ 2 * ((jMax d R + 1 - max 1 ((jMax d R + 1) / 2) : ℕ) : ℝ) := by
    exact_mod_cast he
  linarith only [hr]

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} (t : Schedule F d R s₀)

/-- The rounded schedule supplies the appropriate layer bound, with the
integer next-cap event convenient for induction over the calendar. -/
theorem lowMassCalendar_layer_failure (hR : 0 < R) {z c L : ℝ} (hz : 0 < z) (hc : 0 < c)
    (hL : 0 ≤ L) (hzsmall : 2 * z ≤ 1 / 4)
    (hsize : c + 2 * z ≤ (Real.log 2 / d.rate) / 2)
    {initialCap entry k : ℕ} (hmesh : 2 * (massLevel d R initialCap * gap d R) ≤ z)
    (hm : lowMassCalendarRound d R z c L initialCap entry (k + 1) ≤ t.rounds) :
    let cap := lowMassCalendarCap initialCap k
    let cap' := lowMassCalendarCap initialCap (k + 1)
    let r := lowMassCalendarRound d R z c L initialCap entry k
    let m := lowMassCalendarRound d R z c L initialCap entry (k + 1)
    pathEventWeight t (fun π => prior t π (t.slots * r) ≤ cap ∧
        cap' < prior t π (t.slots * m) ∧ 1 < D d R (prior t π (t.slots * m))) ≤
      Real.exp (-L) * pathEventWeight t (fun π => prior t π (t.slots * r) ≤ cap) := by
  let cap := lowMassCalendarCap initialCap k
  let cap' := lowMassCalendarCap initialCap (k + 1)
  let r := lowMassCalendarRound d R z c L initialCap entry k
  let m := lowMassCalendarRound d R z c L initialCap entry (k + 1)
  let B := massLevel d R cap
  have hg : 0 < gap d R := div_pos d.positive.2.1 hR
  have hnext : cap' = cap / 2 := lowMassCalendarCap_succ _ _
  have hround : m = r + lowMassCalendarAllowance d R z c L cap :=
    lowMassCalendarRound_succ d R z c L initialCap entry k
  have hr : r ≤ m := (lowMassCalendarRound_mono d R z c L initialCap entry) (Nat.le_succ _)
  have hw : 0 ≤ pathEventWeight t (fun π => prior t π (t.slots * r) ≤ cap) := by
    unfold pathEventWeight
    apply Finset.sum_nonneg
    intro π _
    split_ifs
    · exact path_probability_nonneg t hR π
    · rfl
  change pathEventWeight t (fun π => prior t π (t.slots * r) ≤ cap ∧
      cap' < prior t π (t.slots * m) ∧ 1 < D d R (prior t π (t.slots * m))) ≤ _
  by_cases hD : 1 < D d R cap
  · have hcap : 0 < cap := Nat.pos_of_ne_zero (fun h => by simp [h, zeroLevel] at hD)
    have hB : 0 < B := mul_pos (Nat.cast_pos.mpr hcap) hg
    have hJ : 1 ≤ jMax d R := by
      let i : Fin t.slots := ⟨0, t.nonempty⟩
      exact (t.whole.mapsTo (Set.mem_univ i)).2.1.trans (t.whole.mapsTo (Set.mem_univ i)).2.2
    have hfit : 4 * z ≤ B ^ 2 := by
      have hs := massLevel_sq_ge_of_one_lt_dimension d hD
      change Real.log 2 / d.rate ≤ B ^ 2 at hs
      linarith only [hsize, hc, hs]
    have hmesh' : 2 * (B * gap d R) ≤ z := by
      have hh : B ≤ massLevel d R initialCap :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lowMassCalendarCap_le _ _)) hg.le
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hg.le)
        (by norm_num : (0 : ℝ) ≤ 2)).trans hmesh
    refine (pathEventWeight_mono t hR (G := fun π => prior t π (t.slots * r) ≤ cap ∧
      lowMassHalvingAlive d R cap (prior t π (t.slots * m))) ?_).trans ?_
    · intro π _ hπ
      refine ⟨hπ.1, ?_, hπ.2.2⟩
      have h := hπ.2.1
      rw [hnext] at h
      have hn : cap ≤ 2 * prior t π (t.slots * m) := by omega
      have hx : (cap : ℝ) ≤ 2 * (prior t π (t.slots * m) : ℝ) := by exact_mod_cast hn
      unfold massLevel
      nlinarith only [mul_le_mul_of_nonneg_right hx hg.le]
    · by_cases hreach : 2 * z ≤ massLevel d R cap * massLevel d R (jMax d R)
      · have hcount := lowMassCalendarOctaveCount_ge d hR hcap hmesh'
        have hden : 0 < (lowMassCalendarOctaveCount d R z cap : ℝ) :=
          (div_pos hz (by positivity : 0 < 2 * (B * gap d R))).trans_le hcount
        have hbudget : lowMassCalendarOctaveTrials d R z L cap ≤
            ((m - r) * lowMassCalendarOctaveCount d R z cap : ℕ) := by
          rw [hround]
          simp only [Nat.add_sub_cancel_left, lowMassCalendarAllowance, ite_eq_left hD,
            ite_eq_left hreach, Nat.cast_mul]
          exact (div_le_iff₀ hden).mp (Nat.le_ceil _)
        exact lowMassOctave_event_le_exp_of_round_budget t hR hr hm hcap hz hL hfit hreach hbudget
      · have hcount := lowMassCalendarTerminalCount_ge d hJ
        have hden : 0 < (lowMassCalendarTerminalCount d R : ℝ) :=
          (half_pos (Nat.cast_pos.mpr hJ)).trans_le hcount
        have hbudget : lowMassCalendarTerminalTrials d R z c L cap ≤
            ((m - r) * lowMassCalendarTerminalCount d R : ℕ) := by
          rw [hround]
          simp only [Nat.add_sub_cancel_left, lowMassCalendarAllowance, ite_eq_left hD,
            ite_eq_right hreach, Nat.cast_mul]
          exact (div_le_iff₀ hden).mp (Nat.le_ceil _)
        exact lowMassMany_event_le_exp_of_round_budget t hR hr hm hcap hc
          (le_of_not_ge hreach) hzsmall hsize hbudget
  · have hzero : pathEventWeight t (fun π => prior t π (t.slots * r) ≤ cap ∧
        cap' < prior t π (t.slots * m) ∧ 1 < D d R (prior t π (t.slots * m))) = 0 := by
      unfold pathEventWeight
      apply Finset.sum_eq_zero
      intro π _
      refine ite_eq_right (fun hπ => hD ?_)
      exact hπ.2.2.trans_le (dimension_mono d hR
        ((prior_antitone t π (Nat.mul_le_mul_left _ hr)).trans hπ.1))
    rw [hzero]
    exact mul_nonneg (Real.exp_nonneg _) hw

/-- Total additional rounds through saturation. The round carrying the
thermal entry and any later flight padding belong to the surrounding schedule. -/
def lowMassCalendarPlannedRounds (d : Mesh) (R z c L : ℝ) (initialCap : ℕ) : ℕ :=
  lowMassCalendarRound d R z c L initialCap 0 (lowMassCalendarLength initialCap) +
    lowMassCalendarSaturation d R

theorem lowMassCalendarRound_end_add_saturation (d : Mesh) (R z c L : ℝ) (initialCap entry : ℕ) :
    lowMassCalendarRound d R z c L initialCap entry (lowMassCalendarLength initialCap) +
      lowMassCalendarSaturation d R =
        entry + lowMassCalendarPlannedRounds d R z c L initialCap := by
  simp only [lowMassCalendarPlannedRounds, lowMassCalendarRound, zero_add, Nat.add_assoc]

private theorem lowMassCalendar_mass_nonneg (d : Mesh) {R : ℝ} (hR : 0 < R) (s : ℕ) :
    0 ≤ massLevel d R s := mul_nonneg (Nat.cast_nonneg _) (div_pos d.positive.2.1 hR).le

theorem lowMassCalendar_mass_half (d : Mesh) {R : ℝ} (hR : 0 < R) (initialCap k : ℕ) :
    massLevel d R (lowMassCalendarCap initialCap (k + 1)) ≤
      massLevel d R (lowMassCalendarCap initialCap k) / 2 := by
  rw [lowMassCalendarCap_succ]
  let s := lowMassCalendarCap initialCap k
  have hn : 2 * (s / 2) ≤ s := by omega
  have hr : 2 * ((s / 2 : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast hn
  have hg : 0 ≤ gap d R := (div_pos d.positive.2.1 hR).le
  change (↑(s / 2 : ℕ) : ℝ) * gap d R ≤ (s : ℝ) * gap d R / 2
  nlinarith only [mul_le_mul_of_nonneg_right hr hg]

/-- The rounded calendar costs one unit per layer for ceiling, a cubic
and linear geometric sum in the initial mass for the positive octaves,
and a bounded reciprocal-mass sum for the terminal band. -/
theorem lowMassCalendarPlannedRounds_le (d : Mesh) {R z c L : ℝ}
    (hR : 0 < R) (hj : 1 ≤ jMax d R) (hz : 0 < z) (hc : 0 < c) (hL : 0 ≤ L)
    {initialCap : ℕ} (hmesh : 2 * (massLevel d R initialCap * gap d R) ≤ z) :
    let B₀ := massLevel d R initialCap
    let Ω := massLevel d R (jMax d R)
    let N := (lowMassCalendarLength initialCap : ℝ)
    let A := 8 / (lowMassOctaveSuccessFloor d (z / 2) (2 * z) * z)
    let K := 8 / (lowMassManySuccessRate d c (2 * z) * jMax d R)
    (lowMassCalendarPlannedRounds d R z c L initialCap : ℝ) ≤
      N + A * gap d R * ((8 / 7) * B₀ ^ 3 / (2 * z) + 2 * L * B₀) +
        K * (N / Ω ^ 2 + 2 * L / (lowMassCalendarFloor d * Ω)) +
        (lowMassCalendarFloor d / d.δ * R + 1) := by
  let B (k : ℕ) := massLevel d R (lowMassCalendarCap initialCap k)
  let Ω := massLevel d R (jMax d R)
  let n := lowMassCalendarLength initialCap
  let p := lowMassOctaveSuccessFloor d (z / 2) (2 * z)
  let κ := lowMassManySuccessRate d c (2 * z)
  let A := 8 / (p * z)
  let K := 8 / (κ * jMax d R)
  let b := lowMassCalendarFloor d
  let V (k : ℕ) := 1 / max (B k) (b / 2)
  have hg : 0 < gap d R := div_pos d.positive.2.1 hR
  have hΩ : 0 < Ω := mul_pos (Nat.cast_pos.mpr hj) hg
  have hp : 0 < p := (lowMassOctaveSuccessFloor_pos_le d (half_pos hz) (by linarith only [hz])).1
  have hκ : 0 < κ := lowMassManySuccessRate_pos d hc (by positivity)
  have hb : 0 < b := lowMassCalendarFloor_pos d
  have hA : 0 < A := div_pos (by norm_num) (mul_pos hp hz)
  have hK : 0 < K := div_pos (by norm_num) (mul_pos hκ (Nat.cast_pos.mpr hj))
  have hB (k : ℕ) : 0 ≤ B k := lowMassCalendar_mass_nonneg d hR _
  have hhalf (k : ℕ) : B (k + 1) ≤ B k / 2 := lowMassCalendar_mass_half d hR _ k
  have hmono (k : ℕ) : B (k + 1) ≤ B k := (hhalf k).trans (by linarith only [hB k])
  have hVmono (k : ℕ) : V k ≤ V (k + 1) :=
    one_div_le_one_div_of_le ((half_pos hb).trans_le (le_max_right _ _)) (max_le_max (hmono k) le_rfl)
  have hVupper (k : ℕ) : V k ≤ 2 / b := by
    have hh := one_div_le_one_div_of_le (half_pos hb) (le_max_right (B k) (b / 2))
    rw [one_div_div] at hh
    exact hh
  have hVlower (k : ℕ) : 0 ≤ V k :=
    div_nonneg (by norm_num) ((half_pos hb).trans_le (le_max_right _ _)).le
  have hVdebit (k : ℕ) (hk : b ≤ B k) : 1 / B k ≤ V (k + 1) - V k := by
    have hVk : V k = 1 / B k := by
      unfold V
      rw [max_eq_left (by linarith only [hk, hb])]
    have hVnext := one_div_le_one_div_of_le ((half_pos hb).trans_le (le_max_right (B (k + 1)) _))
      (max_le (hhalf k) (div_le_div_of_nonneg_right hk (by norm_num)))
    rw [one_div_div] at hVnext
    rw [hVk]
    change 2 / B k ≤ V (k + 1) at hVnext
    rw [show 2 / B k = 1 / B k + 1 / B k by ring] at hVnext
    linarith only [hVnext]
  let P (k : ℕ) := A * gap d R * ((8 / 7) * B k ^ 3 / (2 * z) + 2 * L * B k) -
    (K * L / Ω) * V k
  let base := 1 + K / Ω ^ 2
  have hstep (k : ℕ) : (lowMassCalendarAllowance d R z c L (lowMassCalendarCap initialCap k) : ℝ) ≤
      base + (P k - P (k + 1)) := by
    let cap := lowMassCalendarCap initialCap k
    have hlin : B k ≤ 2 * (B k - B (k + 1)) := by linarith only [hhalf k]
    have hcub : B k ^ 3 ≤ (8 / 7) * (B k ^ 3 - B (k + 1) ^ 3) := by
      have hpow := pow_le_pow_left₀ (hB (k + 1)) (hhalf k) 3
      nlinarith only [hpow]
    let positive := A * gap d R * ((8 / 7) * (B k ^ 3 - B (k + 1) ^ 3) / (2 * z) +
      2 * L * (B k - B (k + 1)))
    let terminal := K * (1 / Ω ^ 2 + L * (V (k + 1) - V k) / Ω)
    have hp' : 0 ≤ positive := by
      have hpow := pow_le_pow_left₀ (hB (k + 1)) (hmono k) 3
      have h₁ := sub_nonneg.mpr hpow
      have h₂ := sub_nonneg.mpr (hmono k)
      dsimp only [positive]
      positivity
    have ht' : 0 ≤ terminal := by
      have h₁ := sub_nonneg.mpr (hVmono k)
      dsimp only [terminal]
      positivity
    have heq : 1 + positive + terminal = base + (P k - P (k + 1)) := by
      dsimp only [positive, terminal, base, P]
      ring
    rw [← heq]
    by_cases hd : 1 < D d R cap
    · have hcap : 0 < cap := Nat.pos_of_ne_zero (fun h => by simp [h, zeroLevel] at hd)
      have hBk : 0 < B k := mul_pos (Nat.cast_pos.mpr hcap) hg
      by_cases hreach : 2 * z ≤ massLevel d R cap * massLevel d R (jMax d R)
      · have hb0 : B k ≤ massLevel d R initialCap :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (lowMassCalendarCap_le _ _)) hg.le
        have hm : 2 * (B k * gap d R) ≤ z :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb0 hg.le)
            (by norm_num : (0 : ℝ) ≤ 2)).trans hmesh
        have hratio : 0 < z / (2 * (B k * gap d R)) := div_pos hz (by positivity)
        have hcount := lowMassCalendarOctaveCount_ge d hR hcap hm
        have htrials : 0 ≤ lowMassCalendarOctaveTrials d R z L cap := by
          change 0 ≤ 4 / p * (B k ^ 2 / (2 * z) + L)
          positivity
        have hquot : 0 ≤ lowMassCalendarOctaveTrials d R z L cap /
            (lowMassCalendarOctaveCount d R z cap : ℝ) := div_nonneg htrials (hratio.le.trans hcount)
        have hscale : A * gap d R * (B k ^ 3 / (2 * z) + L * B k) ≤ positive := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA.le hg.le)
          exact add_le_add (div_le_div_of_nonneg_right hcub (by positivity))
            (by nlinarith only [mul_le_mul_of_nonneg_left hlin hL])
        change (lowMassCalendarAllowance d R z c L cap : ℝ) ≤ _
        simp only [lowMassCalendarAllowance, ite_eq_left hd, ite_eq_left hreach]
        calc
          _ ≤ lowMassCalendarOctaveTrials d R z L cap /
              (lowMassCalendarOctaveCount d R z cap : ℝ) + 1 := (Nat.ceil_lt_add_one hquot).le
          _ ≤ lowMassCalendarOctaveTrials d R z L cap / (z / (2 * (B k * gap d R))) + 1 :=
            add_le_add (div_le_div_of_nonneg_left htrials hratio hcount) le_rfl
          _ = 1 + A * gap d R * (B k ^ 3 / (2 * z) + L * B k) := by
            change 4 / p * (B k ^ 2 / (2 * z) + L) / (z / (2 * (B k * gap d R))) + 1 = _
            dsimp only [A]
            field_simp [hz.ne', hp.ne', hBk.ne', hg.ne']; ring
          _ ≤ _ := (add_le_add (le_refl 1) hscale).trans (le_add_of_nonneg_right ht')
      · have hJ : 0 < (jMax d R : ℝ) := Nat.cast_pos.mpr hj
        have hcount := lowMassCalendarTerminalCount_ge d hj
        have htrials : 0 ≤ lowMassCalendarTerminalTrials d R z c L cap := by
          change 0 ≤ 4 / κ * (1 / Ω ^ 2 + L / (B k * Ω))
          positivity
        have hquot : 0 ≤ lowMassCalendarTerminalTrials d R z c L cap /
            (lowMassCalendarTerminalCount d R : ℝ) :=
          div_nonneg htrials ((half_pos hJ).le.trans hcount)
        have hVk := hVdebit k (lowMassCalendarFloor_le d hR hd)
        have hscale : K * (1 / Ω ^ 2 + L / (B k * Ω)) ≤ terminal := by
          apply mul_le_mul_of_nonneg_left _ hK.le
          rw [div_mul_eq_div_div]
          refine add_le_add (le_refl _) (div_le_div_of_nonneg_right ?_ hΩ.le)
          rw [← mul_one_div]
          exact mul_le_mul_of_nonneg_left hVk hL
        change (lowMassCalendarAllowance d R z c L cap : ℝ) ≤ _
        simp only [lowMassCalendarAllowance, ite_eq_left hd, ite_eq_right hreach]
        calc
          _ ≤ lowMassCalendarTerminalTrials d R z c L cap / (lowMassCalendarTerminalCount d R : ℝ) + 1 :=
            (Nat.ceil_lt_add_one hquot).le
          _ ≤ lowMassCalendarTerminalTrials d R z c L cap / ((jMax d R : ℝ) / 2) + 1 :=
            add_le_add (div_le_div_of_nonneg_left htrials (half_pos hJ) hcount) le_rfl
          _ = 1 + K * (1 / Ω ^ 2 + L / (B k * Ω)) := by
            change 4 / κ * (1 / Ω ^ 2 + L / (B k * Ω)) / ((jMax d R : ℝ) / 2) + 1 = _
            dsimp only [K]
            field_simp [hκ.ne', hJ.ne', hΩ.ne', hBk.ne']; ring
          _ ≤ _ := by linarith only [hscale, hp']
    · change (lowMassCalendarAllowance d R z c L cap : ℝ) ≤ _
      simp only [lowMassCalendarAllowance, ite_eq_right hd, Nat.cast_zero]
      linarith only [hp', ht']
  have hsum : (∑ k ∈ Finset.range n,
      (lowMassCalendarAllowance d R z c L (lowMassCalendarCap initialCap k) : ℝ)) ≤
      n * base + (P 0 - P n) := by
    calc
      _ ≤ ∑ k ∈ Finset.range n, (base + (P k - P (k + 1))) := Finset.sum_le_sum (fun k _ => hstep k)
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Finset.sum_range_sub']
  have hP : P 0 - P n ≤
      A * gap d R * ((8 / 7) * (B 0) ^ 3 / (2 * z) + 2 * L * B 0) + K * (2 * L / (b * Ω)) := by
    have hpositive : 0 ≤ A * gap d R * ((8 / 7) * B n ^ 3 / (2 * z) + 2 * L * B n) := by
      have hn := hB n
      positivity
    have hterminal := mul_le_mul_of_nonneg_left (hVupper n)
      (show 0 ≤ K * L / Ω by positivity)
    rw [show K * L / Ω * (2 / b) = K * (2 * L / (b * Ω)) by ring] at hterminal
    have hdiscard := mul_nonneg (show 0 ≤ K * L / Ω by positivity) (hVlower 0)
    dsimp only [P]
    nlinarith only [hpositive, hterminal, hdiscard]
  have hcount : (lowMassCalendarPlannedRounds d R z c L initialCap : ℝ) =
      (∑ k ∈ Finset.range n, (lowMassCalendarAllowance d R z c L (lowMassCalendarCap initialCap k) : ℝ)) +
        lowMassCalendarSaturation d R := by
    simp only [lowMassCalendarPlannedRounds, lowMassCalendarRound, zero_add, Nat.cast_add, Nat.cast_sum, n]
  have hSat := lowMassCalendarSaturation_le d hR
  have hB0 : B 0 = massLevel d R initialCap := by simp [B]
  rw [hcount]
  change _ ≤ (n : ℝ) + A * gap d R *
    ((8 / 7) * (massLevel d R initialCap) ^ 3 / (2 * z) + 2 * L * massLevel d R initialCap) +
      K * ((n : ℝ) / Ω ^ 2 + 2 * L / (b * Ω)) + (b / d.δ * R + 1)
  rw [← hB0]
  change (lowMassCalendarSaturation d R : ℝ) ≤ b / d.δ * R + 1 at hSat
  calc
    _ ≤ (n : ℝ) * base + (P 0 - P n) + (b / d.δ * R + 1) := add_le_add hsum hSat
    _ ≤ (n : ℝ) * base +
        (A * gap d R * ((8 / 7) * (B 0) ^ 3 / (2 * z) + 2 * L * B 0) + K * (2 * L / (b * Ω))) +
        (b / d.δ * R + 1) := add_le_add (add_le_add (le_refl _) hP) (le_refl _)
    _ = _ := by dsimp only [base]; ring

/-- The initial level corresponding to the rounded thermal entry cap
at twice the frozen mass fraction. -/
def lowMassCalendarInitialCap (d : Mesh) (θ R : ℝ) : ℕ :=
  ⌈2 * θ * R ^ 2 / d.δ⌉₊

theorem lowMassCalendarInitial_mass_le (d : Mesh) {θ R : ℝ} (hθ : 0 ≤ θ) (hR : 0 < R) :
    massLevel d R (lowMassCalendarInitialCap d θ R) ≤ 2 * θ * R + gap d R := by
  have hδ := d.positive.2.1
  have hg : 0 < gap d R := div_pos hδ hR
  have hceil := (Nat.ceil_lt_add_one (show 0 ≤ 2 * θ * R ^ 2 / d.δ by positivity)).le
  change (lowMassCalendarInitialCap d θ R : ℝ) ≤ 2 * θ * R ^ 2 / d.δ + 1 at hceil
  calc
    _ ≤ (2 * θ * R ^ 2 / d.δ + 1) * gap d R := mul_le_mul_of_nonneg_right hceil hg.le
    _ = _ := by rw [gap]; field_simp [hδ.ne', hR.ne']

theorem lowMassCalendarLength_le_log (initialCap : ℕ) :
    (lowMassCalendarLength initialCap : ℝ) ≤ Real.log ((initialCap : ℝ) + 1) / Real.log 2 + 1 := by
  have h := Nat.pow_log_le_add_one 2 initialCap
  have h' : (2 : ℝ) ^ Nat.log 2 initialCap ≤ (initialCap : ℝ) + 1 := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at hlog
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  simp only [lowMassCalendarLength, Nat.cast_add, Nat.cast_one]
  exact add_le_add ((le_div_iff₀ h₂).mpr hlog) le_rfl

private theorem lowMassCalendarLength_initial_le (d : Mesh) {θ R : ℝ}
    (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hR : 1 ≤ R) (hℓ : 1 ≤ Real.log R) :
    (lowMassCalendarLength (lowMassCalendarInitialCap d θ R) : ℝ) ≤
      ((Real.log (2 / d.δ + 2) + 2) / Real.log 2 + 1) * Real.log R := by
  let U := 2 / d.δ + 2
  have hδ := d.positive.2.1
  have hU : 1 ≤ U := by dsimp only [U]; linarith only [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ.le]
  have hUp : 0 < U := zero_lt_one.trans_le hU
  have hR₀ := zero_lt_one.trans_le hR
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hceil := (Nat.ceil_lt_add_one (show 0 ≤ 2 * θ * R ^ 2 / d.δ by positivity)).le
  have hcap₁ : (lowMassCalendarInitialCap d θ R : ℝ) + 1 ≤ U * R ^ 2 := by
    have hθR : 2 * θ * R ^ 2 / d.δ ≤ 2 * R ^ 2 / d.δ := by
      apply div_le_div_of_nonneg_right _ hδ.le
      nlinarith only [mul_le_mul_of_nonneg_right hθ₁ (sq_nonneg R)]
    have hR₂ : 1 ≤ R ^ 2 := one_le_pow₀ hR
    change (lowMassCalendarInitialCap d θ R : ℝ) ≤ 2 * θ * R ^ 2 / d.δ + 1 at hceil
    dsimp only [U]
    rw [show (2 / d.δ + 2) * R ^ 2 = 2 * R ^ 2 / d.δ + 2 * R ^ 2 by ring]
    linarith only [hθR, hR₂, hceil]
  have hlog := Real.log_le_log (show 0 < (lowMassCalendarInitialCap d θ R : ℝ) + 1 by positivity) hcap₁
  rw [Real.log_mul hUp.ne' (pow_ne_zero _ hR₀.ne'), Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hUlog := Real.log_nonneg hU
  have hprod := mul_le_mul_of_nonneg_left hℓ hUlog
  have h : Real.log ((lowMassCalendarInitialCap d θ R : ℕ) + 1) ≤
      (Real.log U + 2) * Real.log R := by
    nlinarith only [hlog, hprod]
  refine (lowMassCalendarLength_le_log _).trans ?_
  calc
    _ ≤ (Real.log U + 2) * Real.log R / Real.log 2 + 1 :=
      add_le_add (div_le_div_of_nonneg_right h h₂.le) le_rfl
    _ = ((Real.log U + 2) / Real.log 2) * Real.log R + 1 := by ring
    _ ≤ ((Real.log U + 2) / Real.log 2) * Real.log R + Real.log R :=
      add_le_add (le_refl _) hℓ
    _ = _ := by change _ = ((Real.log U + 2) / Real.log 2 + 1) * Real.log R; ring

theorem lowMassCalendarInitial_mesh_eventually (d : Mesh) {θ z : ℝ} (hθ : 0 ≤ θ)
    (hmargin : 4 * θ * d.δ < z) :
    ∀ᶠ R : ℝ in atTop, 2 * (massLevel d R (lowMassCalendarInitialCap d θ R) * gap d R) ≤ z := by
  have hgap : Tendsto (fun R : ℝ => 2 * (d.δ / R) ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, id_eq] using
      (((tendsto_const_nhds (x := d.δ)).div_atTop tendsto_id).pow 2).const_mul 2
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hgap.eventually (eventually_lt_nhds (sub_pos.mpr hmargin))] with R hR hsmall
  have hg : 0 ≤ gap d R := (div_pos d.positive.2.1 hR).le
  have hmain := mul_le_mul_of_nonneg_right (lowMassCalendarInitial_mass_le d hθ hR) hg
  have hiden : (2 * θ * R + gap d R) * gap d R = 2 * θ * d.δ + (d.δ / R) ^ 2 := by
    rw [gap]
    field_simp [hR.ne']
  rw [hiden] at hmain
  linarith only [hmain, hsmall]

/-- In the frozen order, the physical time of the calendar, including
saturation, is bounded by `C θ^3 R^3 + o(R^3)`. The coefficient and the
vanishing error depend on the fixed mesh and the octave parameters.
The fraction is held fixed while taking the large-radius limit. -/
theorem lowMassCalendar_duration_frozen (d : Mesh) {z c : ℝ} (hz : 0 < z) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → 4 * θ * d.δ < z →
        ∀ᶠ R : ℝ in atTop,
          (lowMassCalendarPlannedRounds d R z c (Real.log R ^ 2)
            (lowMassCalendarInitialCap d θ R) : ℝ) * (τ₀ d * R) / R ^ 3 ≤ C * θ ^ 3 + e R := by
  let p := lowMassOctaveSuccessFloor d (z / 2) (2 * z)
  let κ := lowMassManySuccessRate d c (2 * z)
  let b := lowMassCalendarFloor d
  let U := 2 / d.δ + 2
  let nC := (Real.log U + 2) / Real.log 2 + 1
  let A := 8 / (p * z)
  let ρ := 8 / κ
  let α := A * d.δ * (8 / 7) / (2 * z)
  let β := A * d.δ * 2 * (2 + d.δ)
  let C₁ := nC + β
  let C₂ := ρ * 8 * d.δ * nC
  let C₃ := 4 * α * d.δ ^ 3 + ρ * 8 * d.δ / b + b / d.δ + 1
  have hδ := d.positive.2.1
  have hτ : 0 < τ₀ d := div_pos (by positivity)
    (mul_pos ((by norm_num : (0 : ℝ) < 3 / 4).trans d.positive.2.2.2.2.1.1) hδ)
  have hp : 0 < p := (lowMassOctaveSuccessFloor_pos_le d (half_pos hz) (by linarith only [hz])).1
  have hκ : 0 < κ := lowMassManySuccessRate_pos d hc (by positivity)
  have hb : 0 < b := lowMassCalendarFloor_pos d
  have hA : 0 < A := div_pos (by norm_num) (mul_pos hp hz)
  have hρ : 0 < ρ := div_pos (by norm_num) hκ
  have hα : 0 < α := by dsimp only [α]; positivity
  have hUlog : 0 ≤ Real.log U := Real.log_nonneg (by
    dsimp only [U]
    linarith only [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ.le])
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hnC : 0 ≤ nC := by dsimp only [nC]; positivity
  let e (R : ℝ) := τ₀ d * (C₁ * (Real.log R ^ 2 / R ^ 2) + C₂ * (1 / Real.log R) + C₃ * (1 / R))
  have hRinv : Tendsto (fun R : ℝ => 1 / R) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0))
  have hlogInv : Tendsto (fun R : ℝ => 1 / Real.log R) atTop (𝓝 0) := by
    exact hRinv.comp Real.tendsto_log_atTop
  have hlogR : Tendsto (fun R : ℝ => Real.log R ^ 2 / R) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hlogR₂ : Tendsto (fun R : ℝ => Real.log R ^ 2 / R ^ 2) atTop (𝓝 0) := by
    have hf (R : ℝ) : Real.log R ^ 2 / R * (1 / R) = Real.log R ^ 2 / R ^ 2 := by
      rw [mul_one_div, ← div_mul_eq_div_div, ← pow_two]
    simpa only [hf, mul_zero] using hlogR.mul hRinv
  have he : Tendsto e atTop (𝓝 0) := by
    simpa only [e, mul_zero, add_zero] using
      (((hlogR₂.const_mul C₁).add (hlogInv.const_mul C₂)).add (hRinv.const_mul C₃)).const_mul (τ₀ d)
  refine ⟨τ₀ d * (32 * α), by positivity, e, he, ?_⟩
  intro θ hθ hθ₁ hmargin
  have hlargeLog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 d.δ))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlargeLog,
    lowMassCalendarInitial_mesh_eventually d hθ hmargin] with R hR hℓmax hmesh
  let cap := lowMassCalendarInitialCap d θ R
  let B := massLevel d R cap
  let Ω := massLevel d R (jMax d R)
  let n := (lowMassCalendarLength cap : ℝ)
  let J := (jMax d R : ℝ)
  let ℓ := Real.log R
  let L := ℓ ^ 2
  let K := 8 / (κ * J)
  have hR₀ := zero_lt_one.trans_le hR
  have hℓ : 1 ≤ ℓ := (le_max_left _ _).trans hℓmax
  have hℓ₀ := zero_lt_one.trans_le hℓ
  have hℓsq : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ
  have hℓδ : d.δ ≤ ℓ ^ 2 :=
    (le_max_right _ _).trans (hℓmax.trans (by nlinarith only [mul_nonneg hℓ₀.le (sub_nonneg.mpr hℓ)]))
  have hj : 1 ≤ jMax d R := by
    rw [jMax, Nat.one_le_floor_iff, le_div_iff₀ hδ, one_mul]
    exact hℓδ
  have hJ : 0 < J := Nat.cast_pos.mpr hj
  have hg : 0 < gap d R := div_pos hδ hR₀
  have hΩ : 0 < Ω := mul_pos hJ hg
  have hL : 0 ≤ L := sq_nonneg _
  have hn : n ≤ nC * ℓ := lowMassCalendarLength_initial_le d hθ hθ₁ hR hℓ
  have hB : 0 ≤ B := lowMassCalendar_mass_nonneg d hR₀ cap
  have hov : ℓ ^ 2 / 2 ≤ Ω * R := by
    have hh := mul_le_mul_of_nonneg_right (lowMassMany_topFrequency_bounds (d := d) hR₀ hj).1 hR₀.le
    have hh' : bandwidth R / 2 * R = ℓ ^ 2 / 2 := by dsimp only [bandwidth, ℓ]; field_simp
    simpa only [hh'] using hh
  have hgj : Ω * R = d.δ * J := by
    dsimp only [Ω, massLevel, gap, J]
    field_simp
  have hJI : 1 / J ≤ 2 * d.δ / ℓ ^ 2 := by
    refine (div_le_iff₀ hJ).mpr ?_
    calc
      1 = ℓ ^ 2 / (ℓ ^ 2) := (div_self (pow_ne_zero _ hℓ₀.ne')).symm
      _ ≤ (2 * (Ω * R)) / (ℓ ^ 2) :=
        div_le_div_of_nonneg_right (by linarith only [hov]) hL
      _ = _ := by rw [hgj]; ring
  have hOI : 1 / (Ω * R) ≤ 2 := by
    apply (div_le_iff₀ (mul_pos hΩ hR₀)).mpr
    linarith only [hov, hℓsq]
  have hBscaled : B / R ≤ 2 * θ + d.δ / R ^ 2 := by
    refine (div_le_div_of_nonneg_right (lowMassCalendarInitial_mass_le d hθ hR₀) hR₀.le).trans_eq ?_
    change (2 * θ * R + gap d R) / R = _
    rw [gap]
    field_simp
  have hR₂ : 1 ≤ R ^ 2 := one_le_pow₀ hR
  have hBmax : B / R ≤ 2 + d.δ := by
    have hh := div_le_self hδ.le hR₂
    exact hBscaled.trans (by linarith only [hθ₁, hh])
  have hBcube : (B / R) ^ 3 ≤ 32 * θ ^ 3 + 4 * d.δ ^ 3 * (1 / R) := by
    have hsum := pow_le_pow_left₀ (div_nonneg hB hR₀.le) hBscaled 3
    have hcube (a b : ℝ) (ha : 0 ≤ a) (hb' : 0 ≤ b) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
      nlinarith only [mul_nonneg (add_nonneg ha hb') (sq_nonneg (a - b))]
    have hh := hsum.trans (hcube (2 * θ) (d.δ / R ^ 2) (by positivity) (by positivity))
    have hR₅ : 1 ≤ R ^ 5 := one_le_pow₀ hR
    have hInv : 1 / R ^ 6 ≤ 1 / R := by
      apply one_div_le_one_div_of_le hR₀
      have hh := mul_le_mul_of_nonneg_right hR₅ hR₀.le
      nlinarith only [hh]
    have heq : (d.δ / R ^ 2) ^ 3 = d.δ ^ 3 * (1 / R ^ 6) := by ring
    rw [heq] at hh
    nlinarith only [hh, mul_le_mul_of_nonneg_left hInv (show 0 ≤ d.δ ^ 3 by positivity)]
  have hRounding : n / R ^ 2 ≤ nC * (L / R ^ 2) := by
    have hℓL : ℓ ≤ L := by
      dsimp only [L]
      nlinarith only [mul_nonneg hℓ₀.le (sub_nonneg.mpr hℓ)]
    have hh := hn.trans (mul_le_mul_of_nonneg_left hℓL hnC)
    calc
      _ ≤ nC * L / R ^ 2 := div_le_div_of_nonneg_right hh (sq_nonneg R)
      _ = _ := by ring
  have hCubic : A * gap d R * ((8 / 7) * B ^ 3 / (2 * z)) / R ^ 2 ≤
      32 * α * θ ^ 3 + (4 * α * d.δ ^ 3) * (1 / R) := by
    calc
      _ = α * (B / R) ^ 3 := by dsimp only [α, gap]; ring
      _ ≤ α * (32 * θ ^ 3 + 4 * d.δ ^ 3 * (1 / R)) := mul_le_mul_of_nonneg_left hBcube hα.le
      _ = _ := by ring
  have hLinear : A * gap d R * (2 * L * B) / R ^ 2 ≤ β * (L / R ^ 2) := by
    calc
      _ = (A * d.δ * 2 * (L / R ^ 2)) * (B / R) := by rw [gap]; ring
      _ ≤ (A * d.δ * 2 * (L / R ^ 2)) * (2 + d.δ) :=
        mul_le_mul_of_nonneg_left hBmax (by positivity)
      _ = _ := by dsimp only [β]; ring
  have hTerminal₁ : K * (n / Ω ^ 2) / R ^ 2 ≤ C₂ * (1 / ℓ) := by
    have hprod := mul_le_mul_of_nonneg' hn hJI (by positivity : 0 ≤ 1 / J)
      (by positivity : 0 ≤ nC * ℓ)
    have hprod' := mul_le_mul_of_nonneg' hprod
      (pow_le_pow_left₀ (show 0 ≤ 1 / (Ω * R) by positivity) hOI 2)
      (by positivity : 0 ≤ (1 / (Ω * R)) ^ 2)
      (by positivity : 0 ≤ nC * ℓ * (2 * d.δ / ℓ ^ 2))
    calc
      _ = ρ * (n * (1 / J) * (1 / (Ω * R)) ^ 2) := by dsimp only [K, ρ]; ring
      _ ≤ ρ * ((nC * ℓ * (2 * d.δ / ℓ ^ 2)) * 2 ^ 2) := mul_le_mul_of_nonneg_left hprod' hρ.le
      _ = _ := by dsimp only [C₂]; field_simp [hℓ₀.ne']; ring
  have hTerminal₂ : K * (2 * L / (b * Ω)) / R ^ 2 ≤ (ρ * 8 * d.δ / b) * (1 / R) := by
    have hLJ : L * (1 / J) ≤ 2 * d.δ := by
      have hh := mul_le_mul_of_nonneg_left hJI hL
      change L * (1 / J) ≤ L * (2 * d.δ / L) at hh
      rwa [mul_div_cancel₀ _ (pow_ne_zero _ hℓ₀.ne')] at hh
    have hT := mul_le_mul_of_nonneg' hLJ hOI
      (by positivity : 0 ≤ 1 / (Ω * R)) (by positivity : 0 ≤ 2 * d.δ)
    calc
      _ = (ρ * 2 / b * (1 / R)) * (L * (1 / J) * (1 / (Ω * R))) := by dsimp only [K, ρ]; ring
      _ ≤ (ρ * 2 / b * (1 / R)) * (2 * d.δ * 2) := mul_le_mul_of_nonneg_left hT (by positivity)
      _ = _ := by ring
  have hSat : (b / d.δ * R + 1) / R ^ 2 ≤ (b / d.δ + 1) * (1 / R) := by
    have hi : 1 / R ^ 2 ≤ 1 / R := by
      apply one_div_le_one_div_of_le hR₀
      nlinarith only [mul_nonneg hR₀.le (sub_nonneg.mpr hR)]
    calc
      _ = (b / d.δ) * (1 / R) + 1 / R ^ 2 := by field_simp
      _ ≤ _ := by nlinarith only [hi]
  have ht := lowMassCalendarPlannedRounds_le d hR₀ hj hz hc hL hmesh
  change (lowMassCalendarPlannedRounds d R z c L cap : ℝ) ≤
    n + A * gap d R * ((8 / 7) * B ^ 3 / (2 * z) + 2 * L * B) +
      K * (n / Ω ^ 2 + 2 * L / (b * Ω)) + (b / d.δ * R + 1) at ht
  have hclock : (lowMassCalendarPlannedRounds d R z c L cap : ℝ) / R ^ 2 ≤
      32 * α * θ ^ 3 + (C₁ * (L / R ^ 2) + C₂ * (1 / ℓ) + C₃ * (1 / R)) := by
    calc
      _ ≤ _ := div_le_div_of_nonneg_right ht (sq_nonneg R)
      _ = n / R ^ 2 + A * gap d R * ((8 / 7) * B ^ 3 / (2 * z)) / R ^ 2 +
          A * gap d R * (2 * L * B) / R ^ 2 + K * (n / Ω ^ 2) / R ^ 2 +
          K * (2 * L / (b * Ω)) / R ^ 2 + (b / d.δ * R + 1) / R ^ 2 := by
        simp only [add_div, mul_add, add_assoc]
      _ ≤ _ := by
        dsimp only [C₁, C₃]
        nlinarith only [hRounding, hCubic, hLinear, hTerminal₁, hTerminal₂, hSat]
  change (lowMassCalendarPlannedRounds d R z c L cap : ℝ) * (τ₀ d * R) / R ^ 3 ≤
    _ + τ₀ d * (C₁ * (L / R ^ 2) + C₂ * (1 / ℓ) + C₃ * (1 / R))
  calc
    _ = τ₀ d * ((lowMassCalendarPlannedRounds d R z c L cap : ℝ) / R ^ 2) := by
      field_simp [hR₀.ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_left hclock hτ.le).trans_eq (by ring)

end QG.Scalar.Records
