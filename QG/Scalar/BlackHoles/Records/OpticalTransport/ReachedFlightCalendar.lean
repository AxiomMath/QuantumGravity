import QG.Scalar.BlackHoles.Records.OpticalTransport.ReachedPacketEvolution
import QG.Scalar.BlackHoles.Records.OpticalTransport.OccupiedBeltForcing
import Mathlib.Data.Finset.Sort

/-! The sorted endpoints of the actual flight calendar, including overlapping controls. -/

noncomputable section

set_option maxHeartbeats 1000000

open Set Filter
open scoped Classical

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {L : Route t}
variable {E : Base x d R} {T : Ports E t} {Tape₀ : Tape} {D₀ : Receiver t L Tape₀}
variable {Y : Engine E} {Z : PortBank T} {U : Lines Y D₀} {counter : Spectrum U.other}
variable {digit : ℕ → U.other.E} {guide : t.Port → ℝ → ℕ → U.guides.E}
variable {J : Registers Z U counter digit} {H : Harmonics} {δ : ℝ}

/-- All rail windows, plus the launch and read window for each port.
The two Boolean labels denote launch and read in that order. -/
abbrev ReachedFlightStage (t : Schedule F d R s₀) :=
  t.Port × (Fin (relays d R) ⊕ Bool)

/-- The actual mounted pulse at a flight stage. -/
def reachedFlightPulse (A : ScheduledFlightOpenings L J H δ guide) (pose : Frame E)
    (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q) (i : ReachedFlightStage t) : Pulse E.kit.H :=
  match i.2 with
  | Sum.inl j => relayChain Z (relayLaunchFirst t) (fun v => (relayLaunch_margin t hR v).1) i.1 j
  | Sum.inr false => scheduledLaunchPulse A pose hR i.1
  | Sum.inr true => scheduledReadPulse A pose hR hm i.1

theorem reachedFlightPulse_window (A : ScheduledFlightOpenings L J H δ guide) (pose : Frame E)
    (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q) (i : ReachedFlightStage t) :
    (reachedFlightPulse A pose hR hm i).window (t.date i.1) (L.recv i.1) := by
  have hl := relayLaunch_margin t hR i.1
  have hr := relayRead_margin L hR hm i.1
  rcases i with ⟨u, j | b⟩
  · obtain ⟨ha, hb⟩ := relayChain_window Z (relayLaunchFirst t) (fun v => (relayLaunch_margin t hR v).1) u j
    exact ⟨ha, hb.trans (hl.2.le.trans (hr.1.trans hr.2.le))⟩
  · cases b
    · exact ⟨hl.1.le, hr.1.trans hr.2.le⟩
    · exact ⟨hl.1.le.trans (hl.2.le.trans hr.1), le_rfl⟩

/-- This timing identifies the reached-word moves with the full pulse array. -/
theorem ScheduledPacketMove.exists_stage
    {A : ScheduledFlightOpenings L J H δ guide} {u : t.Port} {hR : 0 < R} {ι : Type}
    (pose : Frame E) (hm : ∀ q, 0 ≤ L.m q) (move : ScheduledPacketMove A u hR ι) :
    ∃ i : ReachedFlightStage t, move.pulse pose hm = reachedFlightPulse A pose hR hm i ∧
      move.date ∈ Icc (reachedFlightPulse A pose hR hm i).first (reachedFlightPulse A pose hR hm i).last := by
  cases move with
  | launch v hv q hq i => exact ⟨(v, Sum.inr false), rfl, hq⟩
  | rail v hv j q hq => exact ⟨(v, Sum.inl j), rfl, hq⟩
  | read v q hq i => exact ⟨(v, Sum.inr true), rfl, hq⟩

section SortedWindows

variable {K : Hilbert} {α : Type} [Fintype α]

/-- Internal endpoints of the given pulses, cut at the requested start and end. -/
def flightWindowCuts (g : α → Pulse K) (a b : ℝ) : Finset ℝ :=
  insert a (insert b (((Finset.univ.image fun i => (g i).first) ∪
    (Finset.univ.image fun i => (g i).last)).filter fun q => q ∈ Icc a b))

/-- The number of adjacent intervals in the calendar. -/
def flightWindowCells (g : α → Pulse K) (a b : ℝ) : ℕ :=
  (flightWindowCuts g a b).card - 1

/-- Recall sorted endpoint number `n`; dates beyond the end stay at `b`. -/
def flightWindowDate (g : α → Pulse K) (a b : ℝ) (n : ℕ) : ℝ :=
  let s := flightWindowCuts g a b
  if hn : n < s.card then (s.orderEmbOfFin rfl ⟨n, hn⟩ : ℝ) else b

private theorem flightWindowCuts_mem (g : α → Pulse K) {a b q : ℝ} (hab : a ≤ b)
    (hq : q ∈ flightWindowCuts g a b) : q ∈ Icc a b := by
  simp only [flightWindowCuts, Finset.mem_insert, Finset.mem_filter] at hq
  rcases hq with rfl | rfl | hq
  · exact ⟨le_rfl, hab⟩
  · exact ⟨hab, le_rfl⟩
  · exact hq.2

private theorem flightWindowCuts_pos (g : α → Pulse K) (a b : ℝ) :
    0 < (flightWindowCuts g a b).card :=
  Finset.card_pos.mpr ⟨a, Finset.mem_insert_self ..⟩

private theorem flightWindowDate_mem (g : α → Pulse K) {a b : ℝ} {n : ℕ}
    (hn : n < (flightWindowCuts g a b).card) :
    flightWindowDate g a b n ∈ flightWindowCuts g a b := by
  rw [flightWindowDate, dite_eq_left hn]
  exact ((flightWindowCuts g a b).orderIsoOfFin rfl ⟨n, hn⟩).property

private theorem flightWindowDate_lt (g : α → Pulse K) {a b : ℝ} {i j : ℕ}
    (hij : i < j) (hj : j < (flightWindowCuts g a b).card) :
    flightWindowDate g a b i < flightWindowDate g a b j := by
  rw [flightWindowDate, flightWindowDate, dite_eq_left (hij.trans hj), dite_eq_left hj]
  exact ((flightWindowCuts g a b).orderEmbOfFin rfl).strictMono hij

theorem flightWindowDate_first (g : α → Pulse K) {a b : ℝ} (hab : a ≤ b) :
    flightWindowDate g a b 0 = a := by
  let s := flightWindowCuts g a b
  let j := (s.orderIsoOfFin rfl).symm ⟨a, Finset.mem_insert_self ..⟩
  have hj : flightWindowDate g a b j.val = a := by
    rw [flightWindowDate, dite_eq_left j.isLt, ← Finset.coe_orderIsoOfFin_apply]
    exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨a, Finset.mem_insert_self ..⟩)
  by_cases h : j.val = 0
  · simpa only [h] using hj
  · have hlt := flightWindowDate_lt g (Nat.pos_of_ne_zero h) j.isLt
    have hm := flightWindowCuts_mem g hab (flightWindowDate_mem g (flightWindowCuts_pos g a b))
    rw [hj] at hlt
    exact (hlt.not_ge hm.1).elim

theorem flightWindowDate_last (g : α → Pulse K) {a b : ℝ} (hab : a ≤ b) :
    flightWindowDate g a b (flightWindowCells g a b) = b := by
  let s := flightWindowCuts g a b
  let j := (s.orderIsoOfFin rfl).symm ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩
  have hj : flightWindowDate g a b j.val = b := by
    rw [flightWindowDate, dite_eq_left j.isLt, ← Finset.coe_orderIsoOfFin_apply]
    exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply
      ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩)
  have hn : flightWindowCells g a b < s.card := by
    change s.card - 1 < s.card
    have hp : 0 < s.card := flightWindowCuts_pos g a b
    omega
  by_cases h : j.val = flightWindowCells g a b
  · simpa only [h] using hj
  · have hlt : j.val < flightWindowCells g a b := by
      have hj := j.isLt
      unfold flightWindowCells at h ⊢
      change j.val < s.card - 1 at ⊢
      change j.val ≠ s.card - 1 at h
      omega
    have hc := flightWindowDate_lt g hlt hn
    have hm := flightWindowCuts_mem g hab (flightWindowDate_mem g hn)
    rw [hj] at hc
    exact (hc.not_ge hm.2).elim

theorem flightWindowDate_adjacent (g : α → Pulse K) {a b : ℝ} {n : ℕ}
    (hn : n < flightWindowCells g a b) :
    flightWindowDate g a b n < flightWindowDate g a b (n + 1) :=
  flightWindowDate_lt g n.lt_succ_self (by dsimp [flightWindowCells] at hn; omega)

theorem flightWindowDate_no_cut (g : α → Pulse K) {a b q : ℝ} {n : ℕ}
    (hn : n < flightWindowCells g a b) (hq : q ∈ flightWindowCuts g a b) :
    q ∉ Ioo (flightWindowDate g a b n) (flightWindowDate g a b (n + 1)) := by
  let s := flightWindowCuts g a b
  let j := (s.orderIsoOfFin rfl).symm ⟨q, hq⟩
  have hj : flightWindowDate g a b j.val = q := by
    rw [flightWindowDate, dite_eq_left j.isLt, ← Finset.coe_orderIsoOfFin_apply]
    exact congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨q, hq⟩)
  have hhi : n + 1 < s.card := by
    change n < s.card - 1 at hn
    omega
  intro h
  have hlt : n < j.val := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with he | hl
    · rw [he] at hj
      linarith [h.1]
    · have hp := flightWindowDate_lt g hl ((Nat.lt_succ_self n).trans hhi)
      linarith [h.1]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with he | hl
  · rw [← he] at hj
    linarith [h.2]
  · have hp := flightWindowDate_lt g hl j.isLt
    linarith [h.2]

private theorem flightWindow_cell_bounds (g : α → Pulse K) {a b : ℝ} {n : ℕ}
    (hab : a ≤ b) (hn : n < flightWindowCells g a b) :
    a ≤ flightWindowDate g a b n ∧ flightWindowDate g a b (n + 1) ≤ b := by
  have hs : n + 1 < (flightWindowCuts g a b).card := by dsimp [flightWindowCells] at hn; omega
  exact ⟨(flightWindowCuts_mem g hab (flightWindowDate_mem g (n.lt_succ_self.trans hs))).1,
    (flightWindowCuts_mem g hab (flightWindowDate_mem g hs)).2⟩

/-- Every endpoint of every pulse lies outside each open calendar cell. -/
theorem flightWindow_cell_endpoints (g : α → Pulse K) {a b : ℝ} {n : ℕ}
    (hab : a ≤ b) (hn : n < flightWindowCells g a b) (i : α) :
    let cell := Ioo (flightWindowDate g a b n) (flightWindowDate g a b (n + 1))
    (g i).first ∉ cell ∧ (g i).last ∉ cell := by
  have hb := flightWindow_cell_bounds g hab hn
  have hs (q : ℝ) (hq : q ∈ Ioo (flightWindowDate g a b n) (flightWindowDate g a b (n + 1))) :
      q ∈ Icc a b := ⟨hb.1.trans hq.1.le, hq.2.le.trans hb.2⟩
  exact ⟨fun h => flightWindowDate_no_cut g hn
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hs _ h⟩))) h,
    fun h => flightWindowDate_no_cut g hn
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hs _ h⟩))) h⟩

/-- The exact live pulse set on the interior of the cell. -/
def flightWindowActive (g : α → Pulse K) (a b : ℝ) (n : ℕ) : Finset α :=
  Finset.univ.filter fun i => (g i).first ≤ flightWindowDate g a b n ∧
    flightWindowDate g a b (n + 1) ≤ (g i).last

theorem flightWindowActive_iff (g : α → Pulse K) {a b q : ℝ} {n : ℕ}
    (hab : a ≤ b) (hn : n < flightWindowCells g a b)
    (hq : q ∈ Ioo (flightWindowDate g a b n) (flightWindowDate g a b (n + 1))) (i : α) :
    i ∈ flightWindowActive g a b n ↔ q ∈ Ioo (g i).first (g i).last := by
  obtain ⟨hf, hl⟩ := flightWindow_cell_endpoints g hab hn i
  simp only [flightWindowActive, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h.1.trans_lt hq.1, hq.2.trans_le h.2⟩,
    fun h => ⟨le_of_not_gt (fun hi => hf ⟨hi, h.1.trans hq.2⟩),
      le_of_not_gt (fun hi => hl ⟨hq.1.trans h.2, hi⟩)⟩⟩

/-- A pulse outside the live set has zero envelope throughout the closed cell. -/
theorem flightWindow_inactive_shape (g : α → Pulse K) {a b q : ℝ} {n : ℕ}
    (hab : a ≤ b) (hn : n < flightWindowCells g a b)
    (hq : q ∈ Icc (flightWindowDate g a b n) (flightWindowDate g a b (n + 1)))
    (i : α) (hi : i ∉ flightWindowActive g a b n) : (g i).shape q = 0 := by
  by_contra hs
  have hinside := (g i).envelope.2.2.2 (subset_tsupport _ hs)
  obtain ⟨hf, hl⟩ := flightWindow_cell_endpoints g hab hn i
  apply hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    le_of_not_gt (fun h => hf ⟨h, hinside.1.trans_le hq.2⟩),
    le_of_not_gt (fun h => hl ⟨hq.1.trans_lt hinside.2, h⟩)⟩

/-- Removing inactive pulses preserves the full operator, including at the cell endpoints. -/
theorem flightWindow_sum_op (g : α → Pulse K) {a b q : ℝ} {n : ℕ}
    (hab : a ≤ b) (hn : n < flightWindowCells g a b)
    (hq : q ∈ Icc (flightWindowDate g a b n) (flightWindowDate g a b (n + 1))) :
    (∑ i, (g i).op q) = ∑ i ∈ flightWindowActive g a b n, (g i).op q := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  simp only [Pulse.op, flightWindow_inactive_shape g hab hn hq i hi, zero_smul]

theorem flightWindowCells_card (g : α → Pulse K) (a b : ℝ) :
    flightWindowCells g a b ≤ 2 * Fintype.card α + 1 := by
  let first := Finset.univ.image fun i => (g i).first
  let last := Finset.univ.image fun i => (g i).last
  have hf : first.card ≤ Fintype.card α := Finset.card_image_le.trans_eq Finset.card_univ
  have hl : last.card ≤ Fintype.card α := Finset.card_image_le.trans_eq Finset.card_univ
  have h := (Finset.card_insert_le (s := insert b ((first ∪ last).filter (· ∈ Icc a b))) (a := a)).trans
    (Nat.add_le_add_right (Finset.card_insert_le (s := (first ∪ last).filter (· ∈ Icc a b)) (a := b)) 1)
  have hfilter := (Finset.card_filter_le (s := first ∪ last) (p := (· ∈ Icc a b))).trans (Finset.card_union_le _ _)
  change (flightWindowCuts g a b).card ≤ _ at h
  unfold flightWindowCells
  omega

end SortedWindows

/-- The full flight starts with the first possible body tick and ends
at the original return boundary. -/
def reachedFlightStart (R : ℝ) : ℝ := loadTime R + 3

theorem reachedFlight_start_le_end (t : Schedule F d R s₀) (hR : 0 < R) :
    reachedFlightStart R ≤ relayReturnFirst t :=
  (relayReturn_order t hR).1

theorem reachedFlightPulse_whole_window (A : ScheduledFlightOpenings L J H δ guide)
    (pose : Frame E) (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q) (i : ReachedFlightStage t) :
    (reachedFlightPulse A pose hR hm i).window (reachedFlightStart R) (relayReturnFirst t) := by
  have hstart : reachedFlightStart R ≤ t.date i.1 := by
    unfold reachedFlightStart Schedule.date
    exact le_add_of_nonneg_right (by have hτ := thermalTau_pos d; positivity)
  obtain ⟨hf, hl⟩ := reachedFlightPulse_window A pose hR hm i
  exact ⟨hstart.trans hf, hl.trans (relayReceive_le_returnFirst L hR hm i.1)⟩

private theorem reachedFlight_width_le (d : Mesh) {R : ℝ} (hR : 1 ≤ R) :
    Lw d R ≤ R ^ 2 := by
  rw [Lw, ← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le hR
  norm_num
  linarith [d.positive.2.2.1.2]

private theorem reachedFlight_slot_count (t : Schedule F d R s₀) (hR : 1 ≤ R) :
    (t.slots : ℝ) ≤ ((d.list.card : ℝ) / d.δ) * R ^ 2 := by
  rw [thermalSlots_card t, Nat.cast_mul]
  have hδ := d.positive.2.1
  have hlog : (Real.log R)^2 ≤ R^2 :=
    pow_le_pow_left₀ (Real.log_nonneg hR) (Real.log_le_self (zero_lt_one.trans_le hR).le) _
  have hj : (jMax d R : ℝ) ≤ (Real.log R)^2 / d.δ := Nat.floor_le (by positivity)
  calc
    _ ≤ (d.list.card : ℝ) * (R ^ 2 / d.δ) :=
      mul_le_mul_of_nonneg_left (hj.trans (div_le_div_of_nonneg_right hlog hδ.le)) (by positivity)
    _ = _ := by ring

private theorem reachedFlight_relay_count (d : Mesh) {R : ℝ} (hR : 1 ≤ R) :
    (relays d R : ℝ) ≤ 9 * R ^ 3 := by
  have hr := zero_lt_one.trans_le hR
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hr _
  have hlog := Real.log_le_self hr.le
  have hs : (1 + Real.log R)^2 ≤ (2 * R)^2 :=
    pow_le_pow_left₀ (by linarith [Real.log_nonneg hR]) (by linarith) 2
  have hp : 1 ≤ R ^ 3 := one_le_pow₀ hR
  unfold relays
  calc
    _ ≤ 2 * Lw d R * (1 + Real.log R)^2 / R + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ 2 * R ^ 2 * (2 * R)^2 / R + 1 := by
      have hh := mul_le_mul (mul_le_mul_of_nonneg_left (reachedFlight_width_le d hR) (by norm_num : 0 ≤ (2 : ℝ)))
        hs (sq_nonneg _) (by positivity)
      exact add_le_add (div_le_div_of_nonneg_right hh hr.le) le_rfl
    _ = 8 * R ^ 3 + 1 := by field_simp; ring
    _ ≤ _ := by linarith

/-- The literal number of flight controls is polynomial on the thermal
schedule. The budget for any extra rounds is included in `B`. -/
theorem reachedFlightStage_card_le (t : Schedule F d R s₀) (hR : 1 ≤ R) {B : ℝ}
    (hB : 0 ≤ B) (hrounds : (t.rounds : ℝ) ≤ B * R ^ 2) :
    (Fintype.card (ReachedFlightStage t) : ℝ) ≤
      (11 * ((d.list.card : ℝ) / d.δ) * B) * R ^ 7 := by
  have hδ := d.positive.2.1
  have hport : (Fintype.card t.Port : ℝ) ≤ (((d.list.card : ℝ) / d.δ) * B) * R ^ 4 := by
    rw [show Fintype.card t.Port = t.slots * t.rounds from Fintype.card_fin _, Nat.cast_mul]
    exact (mul_le_mul (reachedFlight_slot_count t hR) hrounds (Nat.cast_nonneg _) (by positivity)).trans_eq
      (by ring)
  have hbranches : (relays d R : ℝ) + 2 ≤ 11 * R ^ 3 := by
    linarith [reachedFlight_relay_count d hR, one_le_pow₀ hR (n := 3)]
  simp only [ReachedFlightStage, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  rw [show Fintype.card t.Port = t.slots * t.rounds from Fintype.card_fin _, Nat.cast_mul] at hport
  calc
    _ ≤ (((d.list.card : ℝ) / d.δ) * B * R ^ 4) * (11 * R ^ 3) :=
      mul_le_mul hport hbranches (by positivity) (by positivity)
    _ = _ := by ring

theorem reachedFlight_span_le (t : Schedule F d R s₀) (hR : 1 ≤ R) {B : ℝ}
    (hrounds : (t.rounds : ℝ) ≤ B * R ^ 2) :
    relayReturnFirst t - reachedFlightStart R ≤ (τ₀ d * B + 9) * R ^ 3 := by
  have hτ := thermalTau_pos d
  have hwidth : Lw d R ≤ R ^ 3 :=
    (reachedFlight_width_le d hR).trans (pow_le_pow_right₀ hR (by decide : 2 ≤ 3))
  unfold relayReturnFirst relayBodyEnd reachedFlightStart
  nlinarith only [mul_le_mul_of_nonneg_right hrounds (show 0 ≤ τ₀ d * R from by positivity), hwidth]

/-- Ports that carry a belt mode throughout the closed cell. At any
interior date this is exactly the original eligible live set. -/
def reachedFlightBeltPorts (A : ScheduledFlightOpenings L J H δ guide)
    (pose : Frame E) (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q) (a b : ℝ) (n : ℕ) : Finset t.Port :=
  let g := reachedFlightPulse A pose hR hm
  Finset.univ.filter fun u => relayLaunchFirst t u ≤ flightWindowDate g a b n ∧
    flightWindowDate g a b (n + 1) ≤ L.recv u

theorem reachedFlightBeltPorts_iff (A : ScheduledFlightOpenings L J H δ guide)
    (pose : Frame E) (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q) {a b q : ℝ} {n : ℕ} (hab : a ≤ b)
    (hn : n < flightWindowCells (reachedFlightPulse A pose hR hm) a b)
    (hq : q ∈ Ioo (flightWindowDate (reachedFlightPulse A pose hR hm) a b n)
      (flightWindowDate (reachedFlightPulse A pose hR hm) a b (n + 1))) (u : t.Port) :
    u ∈ reachedFlightBeltPorts A pose hR hm a b n ↔ q ∈ Icc (relayLaunchFirst t u) (L.recv u) := by
  let g := reachedFlightPulse A pose hR hm
  have hl : relayLaunchFirst t u ∉ Ioo (flightWindowDate g a b n) (flightWindowDate g a b (n + 1)) :=
    (flightWindow_cell_endpoints g hab hn (u, Sum.inr false)).1
  have hr : L.recv u ∉ Ioo (flightWindowDate g a b n) (flightWindowDate g a b (n + 1)) :=
    (flightWindow_cell_endpoints g hab hn (u, Sum.inr true)).2
  change q ∈ Ioo (flightWindowDate g a b n) (flightWindowDate g a b (n + 1)) at hq
  simp only [reachedFlightBeltPorts, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h.1.trans hq.1.le, hq.2.le.trans h.2⟩,
    fun h => ⟨le_of_not_gt (fun hi => hl ⟨hi, h.1.trans_lt hq.2⟩),
      le_of_not_gt (fun hi => hr ⟨hq.1.trans_le h.2, hi⟩)⟩⟩

theorem reachedFlightBeltPorts_card (A : ScheduledFlightOpenings L J H δ guide)
    (pose : Frame E) (hR : 1 ≤ R) (hm : ∀ q, 0 ≤ L.m q) {a b : ℝ} {n : ℕ}
    (hn : n < flightWindowCells (reachedFlightPulse A pose (zero_lt_one.trans_le hR) hm) a b) :
    ((reachedFlightBeltPorts A pose (zero_lt_one.trans_le hR) hm a b n).card : ℝ) ≤
      activePortConstant d * R ^ 3 := by
  let g := reachedFlightPulse A pose (zero_lt_one.trans_le hR) hm
  have hlt := flightWindowDate_adjacent g hn
  apply occupiedBelt_active_card_le L hR hm _ (flightWindowDate g a b n)
  intro u hu
  have h := (Finset.mem_filter.mp hu).2
  exact ⟨h.1, hlt.le.trans h.2⟩

end QG.Scalar.Records
