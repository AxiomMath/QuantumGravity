import QG.Scalar.Laboratory.Communication.Offers.HeldRelay

/-! Exact ordinary input and entry columns on the measured main schedule. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Recognition
open private slotStart slotEnd completedRelayCount_bounds faces_active from QG.Scalar.Laboratory.Communication.Offers.RelayIntervals
open private main_landing_other_slots from QG.Scalar.Laboratory.Communication.Offers.MainLanding
open private gatePart_single_generator from QG.Scalar.Laboratory.Communication.Offers.GateInterval
open private held_transfer_disjoint held_port_disjoint from QG.Scalar.Laboratory.Communication.Offers.HeldRelay
open private labTransfer labTransfer_swap labTransfer_spectator from QG.Scalar.Laboratory.Controls.LabTerminalTransfer

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {D : Ordinary A}
  {S ε : ℝ} {y : Means (StageIndex n)} {s : Program}


/-- All ordinary working rails are vacant. Pilot occupations are arbitrary. -/
def MainRailVacant {n : ℕ} (b : StageIndex n → ℕ) : Prop :=
  ∀ r t k, b (StageLayout.rail r t k) = 0

theorem MainRailVacant.station {b : StageIndex n → ℕ} (hb : MainRailVacant b) (r : ℕ) :
    ∀ t k, b (StageLayout.station r t k) = 0 := hb _

theorem MainRailVacant.port {b : StageIndex n → ℕ} (hb : MainRailVacant b) (s : Program) (p : Use) :
    ∀ t k, b ((StageLayout.wiring n).port s p t k) = 0 := hb _

theorem MainRailVacant.stage {b : StageIndex n → ℕ} (hb : MainRailVacant b) (s : Program) :
    ∀ t k, b ((StageLayout.wiring n).stage s t k) = 0 := hb _

theorem MainRailVacant.origin {b : StageIndex n → ℕ} (hb : MainRailVacant b) (s : Program) :
    ∀ t k, b ((StageLayout.wiring n).origin s t k) = 0 := by
  cases hs : s.trial <;> simp only [StageLayout.wiring, StageLayout.origin, hs] <;> exact hb _

private theorem main_origin_live (s : Program) : live ((StageLayout.wiring n).origin s) := by
  cases hs : s.trial <;>
    simp only [StageLayout.wiring, StageLayout.origin, hs, StageLayout.relay, StageLayout.port, StageLayout.side] <;>
    exact StageLayout.rail_live _

private theorem main_long_origin (hLong : s.trial = .long) : (StageLayout.wiring n).origin s = StageLayout.station 0 := by
  rw [StageLayout.station_zero]
  simp only [StageLayout.wiring, StageLayout.origin, hLong]

private theorem main_long_stage (hLong : s.trial = .long) : (StageLayout.wiring n).stage s = StageLayout.station n := by
  rw [StageLayout.station_last]
  simp only [StageLayout.wiring, StageLayout.stage, StageLayout.readRelay, hLong]
  rfl

private theorem main_direct_origin (h : s.trial = .receiver ∨ s.trial = .sender) :
    (StageLayout.wiring n).origin s = (StageLayout.wiring n).port s .entry := by
  rcases h with h | h <;> simp only [StageLayout.wiring, StageLayout.origin, h] <;> rfl

private theorem main_reached_relay (hLong : s.trial = .long) (hr : reached s = true) :
    completedRelayCount s n = n := by
  apply ite_eq_right
  rintro ⟨he, ht⟩
  simp [reached, hLong, he, ht] at hr

/-- The rail carrying the pressed column when the landing gate begins. -/
def mainLandingInput (s : Program) (n : ℕ) : Rails (StageIndex n) :=
  if s.trial = .long then StageLayout.station (completedRelayCount s n) else (StageLayout.wiring n).stage s

/-- A full transfer fixes the common blank if both of its rails are vacant. -/
theorem gateTransfer_vacant (V : Unitary x.H x.H) (I J : Rails (StageIndex n))
    (hI : live I) (hJ : live J) (hSep : separate I J)
    (hV : Canonical.Timing.does D V (.transfer I J))
    (b : StageIndex n → ℕ) (hBI : ∀ t k, b (I t k) = 0) (hBJ : ∀ t k, b (J t k) = 0)
    (v : D.rem.E) : V (D.V b v) = D.V b v := by
  have hCode (t : Bool) : code (I t) b ∧ code (J t) b := by simp [code, hBI, hBJ]
  apply (hV b v).trans
  apply congrArg (fun a => D.V a v)
  funext i
  change labTransfer I J b i = b i
  by_cases hi : i ∈ range (Function.uncurry I)
  · obtain ⟨⟨t, k⟩, rfl⟩ := hi
    change labTransfer I J b (I t k) = b (I t k)
    rw [(labTransfer_swap I J hI hJ hSep hCode t k).1, hBI, hBJ]
  · by_cases hj : i ∈ range (Function.uncurry J)
    · obtain ⟨⟨t, k⟩, rfl⟩ := hj
      change labTransfer I J b (J t k) = b (J t k)
      rw [(labTransfer_swap I J hI hJ hSep hCode t k).2, hBI, hBJ]
    · exact labTransfer_spectator I J b hi hj

variable (C : Canonical.Timing.Circle D S ε y (actions (StageLayout.wiring n) s n) (commands s S n))

/-- The long prefix and transverse hop bring the letter to its actual
pre-landing rail. The same unpressed column remains vacant there. -/
theorem gatePart_pressed_landing_input (hs : s.trial = .long ∨ s.trial = .writer)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    {t : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    {b : StageIndex n → ℕ} (hBlank : MainRailVacant b) (v : D.rem.E) (l : Lab.Letter) :
    G (slotStart (delivery s S n)/S) (D.V b v) = D.V b v ∧
    G (slotStart (delivery s S n)/S) (D.V (pressed ((StageLayout.wiring n).origin s) l b) v) =
      D.V (pressed (mainLandingInput s n) l b) v := by
  rcases hs with hs | hs
  · obtain ⟨V, hV, hStep, hStart⟩ := gatePart_longRelayPrefix C hs hS hn hd ht hG
    have hle := (completedRelayCount_bounds (s := s) hn).2
    have hCut (r : ℕ) (hr : r ≤ completedRelayCount s n) :
        G (longRelayCut s S n t r/S) (D.V b v) = D.V b v ∧
        G (longRelayCut s S n t r/S) (D.V (pressed ((StageLayout.wiring n).origin s) l b) v) =
          D.V (pressed (StageLayout.station r) l b) v := by
      induction r with
      | zero => simp [longRelayCut, hInit, main_long_origin hs]
      | succ r ih =>
        have hp := ih (Nat.le_of_succ_le hr)
        let i : Fin n := ⟨r, hr.trans hle⟩
        have hV' : Canonical.Timing.does D (V i)
            (.transfer (StageLayout.station r) (StageLayout.station (r+1))) := hV i
        have hSep := StageLayout.station_separate (n := n) i.isLt.le i.isLt (by omega)
        have hm (u : x.H.E) : G (longRelayCut s S n t (r+1)/S) u =
            V i (G (longRelayCut s S n t r/S) u) := hStep i hr u
        constructor
        · rw [hm, hp.1]
          exact gateTransfer_vacant (V i) _ _ (StageLayout.station_live r)
            (StageLayout.station_live (r+1)) hSep hV' b (hBlank.station r)
            (hBlank.station (r+1)) v
        · rw [hm, hp.2]
          exact (QG.Scalar.Laboratory.labOrdinaryTransfer_terminal D (V i) _ _ (StageLayout.station_live r)
            (StageLayout.station_live (r+1)) hSep hV' b v (hBlank.station r)
            (hBlank.station (r+1)) l).1
    obtain ⟨hB, hP⟩ := hCut (completedRelayCount s n) le_rfl
    simp only [hStart, mainLandingInput, hs, ite_true, hB, hP, and_self]
  · obtain ⟨H, _, hH, _, hStart, _⟩ := gatePart_writerLanding C hs hS hn hd ht hG
    have hSep := StageLayout.origin_stage_separate (n := n) hn s
    rw [hStart, hStart, hInit, hInit]
    simp only [mainLandingInput, hs, reduceCtorEq, ite_false]
    exact ⟨gateTransfer_vacant H _ _ (main_origin_live s) (StageLayout.rail_live _)
        hSep hH b (hBlank.origin s) (hBlank.stage s) v,
      (QG.Scalar.Laboratory.labOrdinaryTransfer_terminal D H _ _ (main_origin_live s) (StageLayout.rail_live _)
        hSep hH b v (hBlank.origin s) (hBlank.stage s) l).1⟩

/-- Every physical date in the landing slot applies its exact partial
gate to the column already present at the initial face. -/
theorem gatePart_main_partialLanding (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) {a : ℝ}
    (ha : a ∈ Icc (slotStart (delivery s S n)) (slotEnd (delivery s S n))) (u : x.H.E) :
    G (a/S) u = C.partialGate (mainLandingIndex (StageLayout.wiring n) s n) true (a/S)
      (G (slotStart (delivery s S n)/S) u) := by
  let i := mainLandingIndex (StageLayout.wiring n) s n
  refine gatePart_single_generator C hG i (div_le_div_of_nonneg_right ha.1 hS.le) ?_ u ?_
  · intro t ht j hj
    have hLo : slotStart (delivery s S n) ≤ S*t := by
      simpa [mul_comm S t] using (div_le_iff₀ hS).mp ht.1
    have hHi : S*t ≤ slotEnd (delivery s S n) := by
      exact (by simpa [mul_comm S t] using (le_div_iff₀ hS).mp ht.2 : S*t ≤ a).trans ha.2
    apply circle_rate_zero
    rcases main_landing_other_slots C hS hn hd j hj with h | h
    · exact Or.inl (hHi.trans h)
    · exact Or.inr (h.trans hLo)
  · apply progress_before hS (C.smooth i) (faces_active hS (QG.Scalar.Laboratory.landing_interior s hS hn)).1
    change S * (slotStart (delivery s S n) / S) ≤ slotStart (C.slot i)
    rw [show C.slot i = delivery s S n from mainLandingIndex_command C, mul_div_cancel₀ _ hS.ne']

/-- A launched long or transverse letter has the exact partial landing
column at every date of the active landing window. -/
theorem gatePart_pressed_partialLanding (hs : s.trial = .long ∨ s.trial = .writer)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    {t : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    {a : ℝ} (ha : a ∈ Icc (slotStart (delivery s S n)) (slotEnd (delivery s S n)))
    {b : StageIndex n → ℕ} (hBlank : MainRailVacant b) (v : D.rem.E) (l : Lab.Letter) :
    G (a/S) (D.V b v) = C.partialGate (mainLandingIndex (StageLayout.wiring n) s n) true (a/S) (D.V b v) ∧
    G (a/S) (D.V (pressed ((StageLayout.wiring n).origin s) l b) v) =
      C.partialGate (mainLandingIndex (StageLayout.wiring n) s n) true (a/S)
        (D.V (pressed (mainLandingInput s n) l b) v) := by
  obtain ⟨hB, hP⟩ := gatePart_pressed_landing_input C hs hS hn hd ht hG hInit hBlank v l
  simp only [gatePart_main_partialLanding C hS hn hd hG ha, hB, hP, and_self]

/-- After landing, reached programs carry the letter on the entry port,
and the early delay leaves it on its holding station. -/
def mainEntryInput (s : Program) (n : ℕ) : Rails (StageIndex n) :=
  if reached s then (StageLayout.wiring n).port s .entry else StageLayout.station (n/4)

/-- The full landing keeps the common blank and transports the letter
exactly when its pre-landing rail is the landing source. -/
theorem gatePart_pressed_landing (hs : s.trial = .long ∨ s.trial = .writer)
    (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    {t : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    {b : StageIndex n → ℕ} (hBlank : MainRailVacant b) (v : D.rem.E) (l : Lab.Letter) :
    G (slotEnd (delivery s S n)/S) (D.V b v) = D.V b v ∧
    G (slotEnd (delivery s S n)/S) (D.V (pressed ((StageLayout.wiring n).origin s) l b) v) =
      D.V (pressed (mainEntryInput s n) l b) v := by
  obtain ⟨hB, hP⟩ := gatePart_pressed_landing_input C hs hS hn hd ht hG hInit hBlank v l
  obtain ⟨V, hV, hAction⟩ := gatePart_mainLanding C hS hn hd hG
  have hSep := StageLayout.stage_port_separate (n := n) s .entry
  have hVac := gateTransfer_vacant V _ _ (StageLayout.rail_live _) (StageLayout.rail_live _)
    hSep hV b (hBlank.stage s) (hBlank.port s .entry) v
  refine ⟨by rw [hAction, hB, hVac], ?_⟩
  rw [hAction, hP]
  by_cases hr : reached s = true
  · have hRail : mainLandingInput s n = (StageLayout.wiring n).stage s := by
      rcases hs with hs | hs
      · simp [mainLandingInput, hs, main_reached_relay hs hr, main_long_stage hs]
      · simp [mainLandingInput, hs]
    rw [hRail, mainEntryInput, ite_eq_left hr]
    exact (QG.Scalar.Laboratory.labOrdinaryTransfer_terminal D V _ _ (StageLayout.rail_live _) (StageLayout.rail_live _)
      hSep hV b v (hBlank.stage s) (hBlank.port s .entry) l).1
  · have hFalse := Bool.eq_false_of_not_eq_true hr
    have hEarly : s.trial = .long ∧ s.through = false ∧ s.early = true := by
      simpa [reached, and_assoc] using hFalse
    have hRail : mainLandingInput s n = StageLayout.station (n/4) := by
      simp [mainLandingInput, hEarly.1, completedRelayCount, hEarly.2.1, hEarly.2.2]
    rw [hRail, mainEntryInput, ite_eq_right hr]
    have hDis : Disjoint (gateSlots (.transfer ((StageLayout.wiring n).stage s) ((StageLayout.wiring n).port s .entry)))
        (range (Function.uncurry (StageLayout.station (n := n) (n/4)))) := by
      apply held_transfer_disjoint _ _ _
      · rw [main_long_stage hEarly.1]
        exact StageLayout.station_separate le_rfl (by omega) (by omega)
      · exact held_port_disjoint _ _
    let P := QG.Scalar.Laboratory.labPressedWriter D.toColumns (StageLayout.station (n/4))
      (StageLayout.station_live (n/4)) l
    have hComm := pressedWriter_does_commute D _ (StageLayout.station_live (n/4)) l hV hDis
    have h := DFunLike.congr_fun hComm.eq (D.V b v)
    change V (P (D.V b v)) = P (V (D.V b v)) at h
    rw [hVac] at h
    simpa only [P, QG.Scalar.Laboratory.labPressedWriter_apply] using h

/-- All entry read dates share the same blank and the correct pressed
rail. In the two direct trials the blank landing already preceded the
offer, and the actual source is the entry port. -/
theorem gatePart_pressed_entry (hS : 0 < S) (hn : 4 ≤ n) (hd : 4 ∣ n)
    {t : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    {a : ℝ} (ha : |a - terminal s S n .entry| ≤ window S n)
    {b : StageIndex n → ℕ} (hBlank : MainRailVacant b) (v : D.rem.E) (l : Lab.Letter) :
    G (a/S) (D.V b v) = D.V b v ∧
    G (a/S) (D.V (pressed ((StageLayout.wiring n).origin s) l b) v) = D.V (pressed (mainEntryInput s n) l b) v := by
  by_cases hs : s.trial = .long ∨ s.trial = .writer
  · rw [gatePart_entry_fromLanding C hS hn hd ha hG, gatePart_entry_fromLanding C hS hn hd ha hG]
    exact gatePart_pressed_landing C hs hS hn hd ht hG hInit hBlank v l
  · have hDirect : s.trial = .receiver ∨ s.trial = .sender := by
      cases h : s.trial <;> simp_all
    have hr : reached s = true := by rcases hDirect with h | h <;> simp [reached, h]
    rw [gatePart_entry_direct C hDirect hS hn hd ht ha hG,
      gatePart_entry_direct C hDirect hS hn hd ht ha hG, hInit, hInit,
      mainEntryInput, ite_eq_left hr, main_direct_origin hDirect]
    exact ⟨rfl, rfl⟩

end QG.Scalar.Measurements.Laboratory
