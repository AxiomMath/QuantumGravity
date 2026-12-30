import QG.Canonical.Timing
import QG.Scalar.Laboratory.Controls.MainWorkingRoles

/-! The fixed finite address space for the main runs and the local calibrations. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Lab
open QG.Canonical.Timing
open QG.Scalar.Laboratory (MainPilotSite MainPilotLayout TrialDialLayout MainWorkingRole)

namespace QG.Scalar.Measurements.Laboratory

/-- The relay chain includes both endpoints. The two transverse positions have
one working side and the same three pilot presets as a chain position. -/
abbrev StageCenter (n : ℕ) := Fin (n + 1) ⊕ Bool

/-- The working rails at a chain position, transverse position, or receiver port. -/
abbrev StageRail (n : ℕ) := StageCenter n ⊕ (Bool × Fin 3)

/-- A working rail, a writer mode, or one pilot mode in a physical preset. -/
abbrev StageAddress (n : ℕ) :=
  (StageRail n × Bool × Bool) ⊕ ((Bool × Bool × Bool × Fin 4) ⊕ (StageCenter n × Fin 3 × Fin 10))

abbrev StageIndex (n : ℕ) := Fin (Fintype.card (StageAddress n))

def stageIndex (n : ℕ) : StageAddress n ≃ StageIndex n := Fintype.equivFin _

namespace StageLayout

variable {n : ℕ}

def rail (r : StageRail n) : Rails (StageIndex n) := fun t b => stageIndex n (.inl (r, t, b))

def writers (sender : Bool) : Writers (StageIndex n) :=
  fun k b i => stageIndex n (.inr (.inl (sender, k, b, i)))

def pilot (p : StageCenter n) (preset : Fin 3) : Pilot (StageIndex n) :=
  fun j => stageIndex n (.inr (.inr (p, preset, j)))

def relay (i : Fin (n + 1)) : Rails (StageIndex n) := rail (.inl (.inl i))

def side (sender : Bool) : Rails (StageIndex n) := rail (.inl (.inr sender))

/-- Canonical wiring has a total station map. Beyond the installed chain it
returns the terminal relay, which is never a new station. -/
def station (i : ℕ) : Rails (StageIndex n) :=
  relay (if hi : i ≤ n then ⟨i, Nat.lt_succ_of_le hi⟩ else Fin.last n)

@[simp] theorem station_val (i : Fin (n + 1)) : station (n := n) i.val = relay i := by
  simp [station, Nat.le_of_lt_succ i.isLt]

@[simp] theorem station_zero (n : ℕ) : station (n := n) 0 = relay (0 : Fin (n + 1)) := by
  exact station_val 0

@[simp] theorem station_last (n : ℕ) : station (n := n) n = relay (Fin.last n) :=
  station_val (Fin.last n)

def portIndex : Use → Fin 3
  | .entry => 0
  | .first => 1
  | .second => 2

theorem portIndex_injective : Function.Injective portIndex := by
  intro k l h
  cases k <;> cases l <;> first | rfl | contradiction

/-- Stations zero and `n` are the two reading stations. -/
def readRelay (sender : Bool) : Fin (n + 1) :=
  if sender then 0 else Fin.last n

def port (sender : Bool) (k : Use) : Rails (StageIndex n) := rail (.inr (sender, portIndex k))

def stage (s : Program) : Rails (StageIndex n) := relay (readRelay (s.trial == .sender))

def origin (s : Program) : Rails (StageIndex n) :=
  match s.trial with
  | .long => relay 0
  | .writer => side false
  | .sender => port true .entry
  | .receiver => port false .entry

def wiring (n : ℕ) : Wiring (StageIndex n) where
  origin := origin
  chain := station
  stage := stage
  port s := port (s.trial == .sender)
  memories s := writers (s.trial == .sender)

theorem rail_live (r : StageRail n) : live (rail r) := by
  rintro ⟨t, b⟩ ⟨u, d⟩ h
  exact congrArg (fun a : StageRail n × Bool × Bool => a.2)
    (Sum.inl.inj ((stageIndex n).injective h))

theorem rail_separate {r q : StageRail n} (h : r ≠ q) : separate (rail r) (rail q) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨⟨t, b⟩, ht⟩ ⟨⟨u, d⟩, hu⟩
  exact h (congrArg Prod.fst (Sum.inl.inj ((stageIndex n).injective (ht.trans hu.symm))))

theorem relay_separate {i j : Fin (n + 1)} (h : i ≠ j) : separate (relay i) (relay j) :=
  rail_separate (fun he => h (Sum.inl.inj (Sum.inl.inj he)))

theorem station_live (i : ℕ) : live (station (n := n) i) := rail_live _

theorem station_separate {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : i ≠ j) :
    separate (station (n := n) i) (station (n := n) j) := by
  simp only [station, dite_eq_left hi, dite_eq_left hj]
  exact relay_separate (fun he => h (congrArg Fin.val he))

theorem writers_injective (sender : Bool) :
    Function.Injective (fun k : Bool × Bool × Fin 4 => writers (n := n) sender k.1 k.2.1 k.2.2) := by
  rintro ⟨k, b, i⟩ ⟨l, d, j⟩ he
  exact congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj ((stageIndex n).injective he)))

theorem rail_writers_disjoint (r : StageRail n) (sender : Bool) :
    Disjoint (Set.range (Function.uncurry (rail r)))
      (Set.range (fun k : Bool × Bool × Fin 4 => writers (n := n) sender k.1 k.2.1 k.2.2)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨⟨t, b⟩, ht⟩ ⟨⟨k, d, i⟩, hk⟩
  have he := (stageIndex n).injective (ht.trans hk.symm)
  cases he

theorem joins (s : Program) : Lab.joins (wiring n) s n := by
  refine ⟨?_, (fun _ => rail_live _), writers_injective _,
    (fun _ => rail_writers_disjoint _ _), fun _ k l h => ?_⟩
  · cases hs : s.trial <;> simp [wiring, origin, stage, readRelay, hs]
    · rfl
    · exact rail_live _
  · exact rail_separate (fun he => h (portIndex_injective (congrArg Prod.snd (Sum.inr.inj he))))

theorem origin_stage_separate (hn : 4 ≤ n) (s : Program) :
    separate ((wiring n).origin s) ((wiring n).stage s) := by
  cases hs : s.trial
  · simp only [wiring, origin, stage, hs, readRelay]
    apply relay_separate
    intro he
    have hval := congrArg Fin.val he
    simp at hval
    omega
  · simp only [wiring, origin, stage, hs]
    exact rail_separate (by intro he; cases he)
  · simp only [wiring, origin, stage, hs]
    exact rail_separate (by intro he; cases he)
  · simp only [wiring, origin, stage, hs]
    exact rail_separate (by intro he; cases (Sum.inl.inj he))

theorem stage_port_separate (s : Program) (k : Use) :
    separate ((wiring n).stage s) ((wiring n).port s k) :=
  rail_separate (by intro he; cases he)

theorem stage_writers_disjoint (s : Program) :
    Disjoint (Set.range (Function.uncurry ((wiring n).stage s)))
      (Set.range (fun k : Bool × Bool × Fin 4 => (wiring n).memories s k.1 k.2.1 k.2.2)) :=
  rail_writers_disjoint _ _

theorem side_stage_separate (s : Program) :
    separate (side (n := n) (s.trial == .sender)) ((wiring n).stage s) :=
  rail_separate (by intro he; cases (Sum.inl.inj he))

theorem receiver_side (z : Check) (h : z.site.trial = .receiver) (u : Program)
    (hu : u.trial = .writer) : (wiring n).origin u = side (z.site.trial == .sender) := by
  simp only [wiring, origin, h, hu]
  rfl

def readCenter (s : Program) : StageCenter n := .inl (readRelay (s.trial == .sender))

def sourceCenter (s : Program) : StageCenter n :=
  match s.trial with
  | .long | .sender => .inl 0
  | .receiver => .inl (Fin.last n)
  | .writer => .inr false

def mainCenter (s : Program) : MainPilotSite n → StageCenter n
  | .source => sourceCenter s
  | .terminal => readCenter s
  | .relay i => .inl i

def inputPilot (s : Program) : Pilot (StageIndex n) := pilot (sourceCenter s) 0

def outputPilot (s : Program) : Pilot (StageIndex n) := pilot (readCenter s) 1

/-- The source and terminal use distinct presets even when their physical
centers coincide with each other or with a relay. -/
def mainAddress (s : Program) : MainPilotSite n × Fin 10 ↪ StageIndex n where
  toFun a := pilot (mainCenter s a.1) (QG.Scalar.Laboratory.tripleMainPilotPreset a.1) a.2
  inj' := by
    rintro ⟨u, j⟩ ⟨v, k⟩ h
    have he := Sum.inr.inj (Sum.inr.inj ((stageIndex n).injective h))
    have hsite : u = v := by
      have hc := congrArg Prod.fst he
      have hp := congrArg (fun a : StageCenter n × Fin 3 × Fin 10 => a.2.1) he
      change mainCenter s u = mainCenter s v at hc
      change QG.Scalar.Laboratory.tripleMainPilotPreset u = QG.Scalar.Laboratory.tripleMainPilotPreset v at hp
      cases u <;> cases v <;> norm_num [QG.Scalar.Laboratory.tripleMainPilotPreset] at hp
      · rfl
      · rfl
      · exact congrArg MainPilotSite.relay (Sum.inl.inj hc)
    exact Prod.ext hsite (congrArg (fun a : StageCenter n × Fin 3 × Fin 10 => a.2.2) he)

/-- Standby has its terminal at relay one. The other checks share the
terminal pilot with the local main program. -/
def trialTerminalCenter (hn : 4 ≤ n) (z : Check) : StageCenter n :=
  if z.port = .standby then .inl ⟨1, by omega⟩ else readCenter z.site

/-- The direct entrance shares the terminal center at preset zero. Indirect
standby starts at relay zero and the paired entrance is transverse. The
indirect memory and record choices are unused by the canonical check. -/
def trialEntranceCenter (hn : 4 ≤ n) (z : Check) (direct : Bool) : StageCenter n :=
  if direct then trialTerminalCenter hn z else
    if z.port = .standby then .inl 0 else .inr (z.site.trial == .sender)

private theorem trialEntranceCenters_ne (hn : 4 ≤ n) (z : Check) :
    trialEntranceCenter hn z false ≠ trialEntranceCenter hn z true := by
  by_cases h : z.port = .standby
  · simp [trialEntranceCenter, trialTerminalCenter, h]
  · simp [trialEntranceCenter, trialTerminalCenter, readCenter, h]

private def trialPilotKey (hn : 4 ≤ n) (z : Check) : Option Bool → StageCenter n × Fin 3
  | some direct => (trialEntranceCenter hn z direct, 0)
  | none => (trialTerminalCenter hn z, 1)

private theorem trialPilotKey_injective (hn : 4 ≤ n) (z : Check) :
    Function.Injective (trialPilotKey hn z) := by
  intro u v h
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some v =>
      have he := congrArg Prod.snd h
      change (1 : Fin 3) = 0 at he
      contradiction
  | some u =>
    cases v with
    | none =>
      have he := congrArg Prod.snd h
      change (0 : Fin 3) = 1 at he
      contradiction
    | some v =>
      have he := congrArg Prod.fst h
      change trialEntranceCenter hn z u = trialEntranceCenter hn z v at he
      cases u <;> cases v
      · rfl
      · exact (trialEntranceCenters_ne hn z he).elim
      · exact (trialEntranceCenters_ne hn z he.symm).elim
      · rfl

def trialAddress (hn : 4 ≤ n) (z : Check) : Option Bool × Fin 10 ↪ StageIndex n where
  toFun a := pilot (trialPilotKey hn z a.1).1 (trialPilotKey hn z a.1).2 a.2
  inj' := by
    rintro ⟨u, j⟩ ⟨v, k⟩ h
    have he := Sum.inr.inj (Sum.inr.inj ((stageIndex n).injective h))
    have hc := congrArg (fun a : StageCenter n × Fin 3 × Fin 10 => (a.1, a.2.1)) he
    exact Prod.ext (trialPilotKey_injective hn z hc)
      (congrArg (fun a : StageCenter n × Fin 3 × Fin 10 => a.2.2) he)

/-- Each transverse position is one link from its corresponding endpoint. -/
def center (c : Constants) (S : ℝ) : StageCenter n → Space3
  | .inl i => c.length • gridPoint S n i
  | .inr sender => c.length • (gridPoint S n (readRelay sender) + link S n • axis 0)

@[simp] theorem center_zero (c : Constants) (S : ℝ) :
    center c S (.inl (0 : Fin (n + 1))) = 0 := by simp [center, gridPoint]

theorem center_last (hn : 0 < n) (c : Constants) (S : ℝ) :
    center c S (.inl (Fin.last n)) = c.length • (S • axis 2) :=
  QG.Scalar.Laboratory.relay_center_last (s := ⟨false, false, .long, false, fun _ => 0, false, false⟩) c S hn

theorem center_side (c : Constants) (S : ℝ) (sender : Bool) :
    center c S (.inr sender : StageCenter n) =
      center c S (.inl (readRelay sender : Fin (n + 1))) + (c.length * link S n) • axis 0 := by
  simp only [center, smul_add, smul_smul]

theorem center_read (hn : 0 < n) (c : Constants) (S : ℝ) (s : Program) :
    center c S (readCenter (n := n) s) = c.length • readPoint s S := by
  by_cases hs : s.trial = .sender
  · simp [readCenter, readRelay, readPoint, hs]
  · have hb : (s.trial == .sender) = false := beq_eq_false_iff_ne.mpr hs
    simpa only [readCenter, hb, readRelay, Bool.false_eq_true, ite_false, readPoint, hs] using center_last hn c S

theorem center_main (hn : 0 < n) (c : Constants) (S : ℝ) (s : Program) (v : MainPilotSite n) :
    center c S (mainCenter s v) = v.center c s S := by
  cases v with
  | source =>
    cases hs : s.trial
    · simp [mainCenter, sourceCenter, MainPilotSite.center, sourcePoint, hs]
    · simp [mainCenter, sourceCenter, MainPilotSite.center, sourcePoint, hs]
    · simpa only [mainCenter, sourceCenter, MainPilotSite.center, sourcePoint, hs] using center_last hn c S
    · simp only [mainCenter, sourceCenter, MainPilotSite.center, sourcePoint, hs, center_side,
        readRelay, Bool.false_eq_true, ite_false, center_last hn c S, smul_add, smul_smul]
  | terminal => exact center_read hn c S s
  | relay i => rfl

theorem center_trialTerminal (hn : 4 ≤ n) (c : Constants) (S : ℝ) (z : Check) :
    center c S (trialTerminalCenter hn z) = c.length • z.centre S n true := by
  by_cases hs : z.port = .standby
  · simp [trialTerminalCenter, Check.centre, hs, center, gridPoint]
  · rw [trialTerminalCenter, ite_eq_right hs, center_read (by omega : 0 < n)]
    cases hz : z.port <;> simp_all [Check.centre]

theorem center_trialEntrance (hn : 4 ≤ n) (c : Constants) (S : ℝ) (z : Check) (direct : Bool)
    (hAlt : z.alternative direct) :
    center c S (trialEntranceCenter hn z direct) = c.length • z.centre S n direct := by
  cases direct
  · rcases (QG.Scalar.Laboratory.trialIndirect_alternative_iff z).mp hAlt with hs | hp
    · simp [trialEntranceCenter, Check.centre, hs]
    · have hne : z.port ≠ .standby := by rw [hp]; decide
      rw [trialEntranceCenter, ite_eq_right Bool.false_ne_true, ite_eq_right hne, center_side]
      change center c S (readCenter (n := n) z.site) + (c.length * link S n) • axis 0 = _
      rw [center_read (by omega : 0 < n), ← smul_smul]
      simp [Check.centre, hp, smul_add]
  · exact center_trialTerminal hn c S z

private theorem center_relay_side_gap (c : Constants) (S : ℝ)
    (hd : 0 < c.length * cell S n) (i : Fin (n + 1)) (sender : Bool) :
    10 * (c.length * cell S n) ≤ dist (center c S (.inl i))
      (center c S (.inr sender : StageCenter n)) := by
  have hscale : c.length * link S n = 10 * (c.length * cell S n) := by unfold cell; ring
  rw [dist_eq_norm, ← hscale]
  have h := PiLp.norm_apply_le
    (center c S (.inl i) - center c S (.inr sender : StageCenter n)) (0 : Axis)
  have hcoord : (center c S (.inl i) - center c S (.inr sender : StageCenter n)) 0 =
      -(c.length * link S n) := by
    simp [center, gridPoint, axis, EuclideanSpace.single, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply]
  rw [hcoord, Real.norm_eq_abs, abs_neg, abs_of_pos (hscale ▸ by positivity)] at h
  exact h

/-- Even with the two transverse cells included, distinct centers are one
full link apart or more. -/
theorem center_separated (hn : 4 ≤ n) (c : Constants) (S : ℝ)
    (hd : 0 < c.length * cell S n) :
    Pairwise (fun p q : StageCenter n => 10 * (c.length * cell S n) ≤ dist (center c S p) (center c S q)) := by
  let s : Program := ⟨false, false, .long, false, fun _ => 0, false, false⟩
  rintro (i | b) (j | d) h
  · exact QG.Scalar.Laboratory.relay_gap (s := s) hd (fun hEq => h (congrArg Sum.inl hEq))
  · exact center_relay_side_gap c S hd i d
  · rw [dist_comm]
    exact center_relay_side_gap c S hd j b
  · rw [center_side, center_side, dist_add_right]
    apply QG.Scalar.Laboratory.relay_gap (s := s) hd
    intro hEq
    have hb : b = d := by
      have hv := congrArg Fin.val hEq
      cases b <;> cases d <;> simp [readRelay] at hv ⊢ <;> omega
    exact h (congrArg Sum.inr hb)

private theorem pilot_ne_role (p : StageCenter n) (a : Fin 3) (j : Fin 10)
    (s : Program) (r : MainWorkingRole n) :
    pilot p a j ≠ MainWorkingRole.address (wiring n) s r := by
  cases r with
  | source t b =>
    cases hs : s.trial <;> simp only [MainWorkingRole.address, wiring, origin, hs] <;>
      intro he <;> cases (stageIndex n).injective he
  | relay i t b =>
    simp only [MainWorkingRole.address, wiring, station_val]
    intro he
    cases (stageIndex n).injective he
  | stage t b =>
    intro he
    cases (stageIndex n).injective he
  | port k t b =>
    intro he
    cases (stageIndex n).injective he
  | write k b i =>
    intro he
    cases Sum.inr.inj ((stageIndex n).injective he)

theorem pilot_not_places (p : StageCenter n) (a : Fin 3) (j : Fin 10) (s : Program) :
    pilot p a j ∉ places (wiring n) s n := by
  rw [← MainWorkingRole.range_address]
  rintro ⟨r, h⟩
  exact pilot_ne_role p a j s r h.symm

theorem pilot_not_side (p : StageCenter n) (a : Fin 3) (j : Fin 10) (sender : Bool) :
    pilot p a j ∉ Set.range (Function.uncurry (side sender)) := by
  rintro ⟨⟨t, b⟩, h⟩
  cases (stageIndex n).injective h

variable {c : Constants} {x : Realized c} {w : Field x}

/-- The concrete address fields of the canonical laboratory installation.
The opening remains the real physical instrument supplied at each date. -/
def installation (n : ℕ) (modes : OscFrame w (StageIndex n))
    (shapes : StageIndex n → Slice) (install : Program → State x.H)
    (openAt : Program → ℝ → Opening modes) (label : Program → ℤ)
    (switch : Program → ℝ → ℝ)
    (triggers : Program → Instrument x.H x.H (ℕ × (ℕ → ℝ)) (ℕ × (ℕ → ℝ))) :
    Installation w (StageIndex n) where
  modes := modes
  shapes := shapes
  install := install
  openAt := openAt
  station := station
  stage := stage
  rails s := port (s.trial == .sender)
  write s := writers (s.trial == .sender)
  pilot := inputPilot
  output := outputPilot
  label := label
  switch := switch
  triggers := triggers
  clock s := modes.axes (Set.range (outputPilot s))

variable {modes : OscFrame w (StageIndex n)}
    {shapes : StageIndex n → Slice} {install : Program → State x.H}
    {openAt : Program → ℝ → Opening modes} {label : Program → ℤ}
    {switch : Program → ℝ → ℝ}
    {triggers : Program → Instrument x.H x.H (ℕ × (ℕ → ℝ)) (ℕ × (ℕ → ℝ))}
    {S : ℝ}

local notation "T" => installation n modes shapes install openAt label switch triggers

theorem installation_wiring
    (hInput : ∀ s, (openAt s (offer s S n)).input = origin s) : Lab.wiring T S n = wiring n := by
  have h : (fun s => (openAt s (offer s S n)).input) = origin := funext hInput
  simp only [Lab.wiring, installation, wiring, h]

theorem preset_sharing (s u : Program) (hSender : s.trial = .sender ↔ u.trial = .sender) :
    (wiring n).stage s = (wiring n).stage u ∧ (wiring n).port s = (wiring n).port u ∧
    (wiring n).memories s = (wiring n).memories u ∧ outputPilot (n := n) s = outputPilot u ∧
    (s.trial = u.trial → (wiring n).origin s = (wiring n).origin u ∧
      inputPilot (n := n) s = inputPilot u) := by
  have h : (s.trial == .sender) = (u.trial == .sender) := by
    cases hs : s.trial <;> cases hu : u.trial <;> simp_all
  refine ⟨?_, ?_, ?_, ?_, fun hTrial => ?_⟩
  · simp only [wiring, stage, h]
  · simp only [wiring, h]
  · simp only [wiring, h]
  · simp only [outputPilot, readCenter, h]
  · simp only [wiring, origin, inputPilot, sourceCenter, hTrial, and_self]

theorem presets
    (hInput : ∀ s, (openAt s (offer s S n)).input = origin s)
    (hLocated : ∀ s, located shapes (stage s) (c.length • readPoint s S) (c.length * cell S n)) :
    QG.Canonical.Timing.presets T S n := by
  unfold QG.Canonical.Timing.presets
  rw [installation_wiring (label := label) (switch := switch) (triggers := triggers) hInput]
  exact ⟨hLocated, preset_sharing⟩

theorem pilot_not_trialWorking
    (hInput : ∀ s, (openAt s (offer s S n)).input = origin s)
    (p : StageCenter n) (a : Fin 3) (j : Fin 10) (z : Check) :
    pilot p a j ∉ QG.Scalar.Laboratory.trialWorking T z (side (z.site.trial == .sender)) S n := by
  unfold QG.Scalar.Laboratory.trialWorking
  rw [installation_wiring (label := label) (switch := switch) (triggers := triggers) hInput]
  rintro (h | h)
  · exact pilot_not_places p a j z.site h
  · by_cases hz : z.port = .paired
    · exact pilot_not_side p a j _ (by simpa only [hz, ite_true] using h)
    · simp only [hz, ite_false, Set.mem_empty_iff_false] at h

/-- Use the supplied physical dials at all and only the fixed main addresses. -/
def mainPilotLayout (s : Program)
    (sourceDials : Dials modes (inputPilot s))
    (terminalDials : Dials modes (outputPilot s))
    (relayDials : ∀ i : Fin (n + 1), Dials modes (pilot (.inl i) 2))
    (endSwitch : ℝ → ℝ) (y : Means (StageIndex n)) : MainPilotLayout T s n where
  address := mainAddress s
  source_eq := rfl
  sourceDials := sourceDials
  terminalDials := terminalDials
  relayDials := relayDials
  endSwitch := endSwitch
  y := y

@[simp] theorem main_grid_last (s : Program)
    (sourceDials : Dials modes (inputPilot s))
    (terminalDials : Dials modes (outputPilot s))
    (relayDials : ∀ i : Fin (n + 1), Dials modes (pilot (.inl i) 2))
    (endSwitch : ℝ → ℝ) (y : Means (StageIndex n)) :
    (mainPilotLayout (shapes := shapes) (install := install) (openAt := openAt) (label := label)
      (switch := switch) (triggers := triggers) s sourceDials terminalDials relayDials endSwitch y).grid.last =
      (T).output s := rfl

/-- The trial dials are taken from the same physical preset addresses. -/
def trialDialLayout (hn : 4 ≤ n) (z : Check)
    (entranceDials : ∀ direct, Dials modes (pilot (trialEntranceCenter hn z direct) 0))
    (terminalDials : Dials modes (pilot (trialTerminalCenter hn z) 1))
    (entranceSwitch : Bool → ℝ → ℝ) (terminalSwitch : ℝ → ℝ) : TrialDialLayout modes :=
  TrialDialLayout.ofAddresses (trialAddress hn z) entranceDials terminalDials entranceSwitch terminalSwitch

theorem trial_dials_separated (hn : 4 ≤ n) (z : Check)
    (entranceDials : ∀ direct, Dials modes (pilot (trialEntranceCenter hn z direct) 0))
    (terminalDials : Dials modes (pilot (trialTerminalCenter hn z) 1))
    (entranceSwitch : Bool → ℝ → ℝ) (terminalSwitch : ℝ → ℝ) (direct : Bool) :
    let L := trialDialLayout hn z entranceDials terminalDials entranceSwitch terminalSwitch
    Disjoint (Set.range (L.entrance direct)) (Set.range L.terminal) := by
  cases direct <;>
    exact TrialDialLayout.ofAddresses_separated (trialAddress hn z) entranceDials terminalDials
      entranceSwitch terminalSwitch _

end StageLayout

end QG.Scalar.Measurements.Laboratory
