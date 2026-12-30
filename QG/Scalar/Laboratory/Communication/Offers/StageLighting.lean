import QG.Scalar.Laboratory.Communication.Offers.StagePlacement
import QG.Scalar.Measurements.Survey.Apparatus.PilotLighting
import QG.Scalar.Laboratory.Controls.LabOpeningGaugePilots

/-! Smooth calibrated row programmes on the fixed physical address family. -/

noncomputable section

open Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.Lab QG.Canonical.CellPatterns QG.Canonical.Timing
open QG.Scalar.Laboratory QG.Boson

namespace QG.Scalar.Measurements.Laboratory.StageLighting

open StageTemplates (library shapes)

/-- One uniform control bound for the printed rows, both main and trial
switches, and the entire finite tag table. -/
def control : ℝ :=
  max library.control (max mainLighting.choose (max tags_bounded.choose (2 * pilotSwitch_scaled_slew.choose)))

theorem control_pos : 0 < control := lt_of_lt_of_le library.positive (le_max_left _ _)

private theorem main_bound : mainLighting.choose ≤ control := (le_max_left _ _).trans (le_max_right _ _)
private theorem tag_bound : tags_bounded.choose ≤ control :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
private theorem switch_bound : 2 * pilotSwitch_scaled_slew.choose ≤ control :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem printed_mono {ι : Type} {F : ι → Slice} {L : Pilot ι} {p : Space3} {d A B : ℝ}
    (hA : 0 ≤ A) (hle : A ≤ B) (h : printed F L p d A) : printed F L p d B := by
  obtain ⟨hInj, hPure, M, hControl, hRow⟩ := h
  refine ⟨hInj, hPure, M, fun t => (hControl t).trans ?_, hRow⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA hle 2) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

variable {n : ℕ} {c : Constants} {x : Realized c} {w : Field x} {S : ℝ}

private theorem cell_pos (hn : 4 ≤ n) (hS : 0 < S) : 0 < cell S n := by
  have hn' : 0 < n := by omega
  unfold cell link
  positivity

theorem source_switch_smooth (hn : 4 ≤ n) (hS : 0 < S) (s : Program) (k : ℕ) :
    ContDiff ℝ k (mainSourceSwitch s S n) :=
  (pilotSwitch_valid _ _ (cell_pos hn hS)).1 k

theorem source_switch_at_offer (hn : 4 ≤ n) (hS : 0 < S) (s : Program) (t : ℝ)
    (ht : |t - offer s S n| ≤ 0.01 * cell S n) : mainSourceSwitch s S n t = if s.accept then 1 else 0 := by
  have h := (pilotSwitch_valid s.accept (offer s S n) (cell_pos hn hS)).2 t
  cases hs : s.accept
  · exact h.2.2 (Or.inl hs)
  · exact h.2.1 hs ht

variable (hd : 0 < c.length * cell S n) {modes : OscFrame w (StageIndex n)}
variable (install : Program → State x.H) (openAt : Program → ℝ → Opening modes)
  (triggers : Program → Instrument x.H x.H (ℕ × (ℕ → ℝ)) (ℕ × (ℕ → ℝ)))

local notation "T" => StageLayout.installation n modes (shapes c S hd) install openAt mainTag
  (fun s => mainSourceSwitch s S n) triggers

/-- Select the exact smooth main means on the actual installed grid. -/
theorem main_grid_lighting (hn : 4 ≤ n) (hS : 0 < S)
    (hInput : ∀ s, (openAt s (offer s S n)).input = StageLayout.origin s)
    (s : Program) (L : MainPilotLayout T s n) (hAddress : L.address = StageLayout.mainAddress s) :
    let Q := (L.withLighting S).grid
    Q.last = (T).output s ∧ library.grid T S n s Q ∧ marked T S n s Q ∧
      stencil Q (Lab.wiring T S n) (shapes c S hd) s S control ∧
      lighting Q s S control ((T).label s) ((T).switch s) := by
  intro Q
  have hAddress' : (L.withLighting S).address = StageLayout.mainAddress s := hAddress
  obtain ⟨hGrid, hMarked, hStencil⟩ := StagePlacement.main_grid hd install openAt
    (fun s => mainSourceSwitch s S n) triggers hn hInput s (L.withLighting S) hAddress'
  obtain ⟨hMod, hTag, hSource, hEnd, hSmooth, hRows⟩ := mainLighting.choose_spec.2 L hS (by omega : 0 < n)
  obtain ⟨hPrinted, hTerminal, hRelays, hFresh⟩ := hStencil
  refine ⟨?_, hGrid, hMarked, ⟨printed_mono library.positive.le (le_max_left _ _) hPrinted,
    printed_mono library.positive.le (le_max_left _ _) hTerminal,
    fun i => printed_mono library.positive.le (le_max_left _ _) (hRelays i), hFresh⟩, ?_⟩
  · change (fun j => (L.withLighting S).address (.terminal, j)) = _
    rw [hAddress']
    rfl
  · refine ⟨hMod, hTag.trans main_bound, hSource, hEnd, hSmooth, fun t ht => ?_⟩
    obtain ⟨hOutside, hSlew, hValue⟩ := hRows t ht
    exact ⟨hOutside, hSlew.trans (mul_le_mul_of_nonneg_right main_bound (Nat.cast_nonneg _)), hValue⟩

def entrySwitch (z : Check) (S : ℝ) (n : ℕ) (direct : Bool) : ℝ → ℝ :=
  pilotSwitch z.site.accept (z.whenOffered S n direct) (cell S n)

def endSwitch (z : Check) (S : ℝ) (n : ℕ) : ℝ → ℝ :=
  pilotSwitch true (z.whenRead S n .second) (cell S n)

private def trialRole (z : Check) : Option Bool → Prop
  | none => True
  | some direct => z.alternative direct

private def trialSwitch (z : Check) (S : ℝ) (n : ℕ) : Option Bool → ℝ → ℝ
  | none => endSwitch z S n
  | some direct => entrySwitch z S n direct

def trialMeans (hn : 4 ≤ n) (z : Check) (S : ℝ) : Means (StageIndex n) :=
  fun k t => ∑ a : Option Bool × Fin 10,
    if StageLayout.trialAddress hn z a = k ∧ trialRole z a.1 then
      gain n * targetRow S (extraTag z a.1) (trialSwitch z S n a.1) (S*t) a.2 else 0

private theorem trialMeans_at (hn : 4 ≤ n) (z : Check) (S t : ℝ)
    (r : Option Bool) (j : Fin 10) (h : trialRole z r) :
    trialMeans hn z S (StageLayout.trialAddress hn z (r, j)) t =
      gain n * targetRow S (extraTag z r) (trialSwitch z S n r) (S*t) j := by
  unfold trialMeans
  rw [Finset.sum_eq_single (r, j)]
  · simp only [true_and, h, ite_true]
  · intro a _ ha
    rw [ite_eq_right (fun he => ha ((StageLayout.trialAddress hn z).injective he.1))]
  · simp

private theorem trialMeans_smooth (hn : 4 ≤ n) (hS : 0 < S) (z : Check) (k : StageIndex n) (m : ℕ) :
    ContDiff ℝ m (trialMeans hn z S k) := by
  apply ContDiff.sum
  rintro ⟨r, j⟩ _
  split_ifs
  · have hSwitch : ContDiff ℝ m (trialSwitch z S n r) := by
      cases r with
      | none => exact (pilotSwitch_valid true (z.whenRead S n .second) (cell_pos hn hS)).1 m
      | some direct => exact (pilotSwitch_valid z.site.accept (z.whenOffered S n direct) (cell_pos hn hS)).1 m
    apply contDiff_const.mul
    fin_cases j <;> simp [targetRow] <;> fun_prop
  · exact contDiff_const

/-- Choose the fixed smooth entrance and end switches for the calibrated trial. -/
def trialGrid (hn : 4 ≤ n) (z : Check)
    (entranceDials : ∀ direct, Dials modes (StageLayout.pilot (StageLayout.trialEntranceCenter hn z direct) 0))
    (terminalDials : Dials modes (StageLayout.pilot (StageLayout.trialTerminalCenter hn z) 1)) : TrialGrid modes :=
  dualTrialGrid (StageLayout.trialDialLayout hn z entranceDials terminalDials (entrySwitch z S n) (endSwitch z S n)) z

private theorem trialPrinted (hn : 4 ≤ n) (z : Check)
    (entranceDials : ∀ direct, Dials modes (StageLayout.pilot (StageLayout.trialEntranceCenter hn z direct) 0))
    (terminalDials : Dials modes (StageLayout.pilot (StageLayout.trialTerminalCenter hn z) 1)) :
    let Q := trialGrid (S := S) hn z entranceDials terminalDials
    printed (shapes c S hd) Q.terminal (c.length • z.centre S n true) (c.length * cell S n) control ∧
      ∀ direct, z.alternative direct → printed (shapes c S hd) (Q.entrance direct).entry
        (c.length • z.centre S n direct) (c.length * cell S n) control := by
  intro Q
  have hBound : triplePatternLibrary.control ≤ control := le_max_left _ _
  have hEnd (j : Fin 10) : Dilated (shapes c S hd (Q.terminal j))
      (triplePatternLibrary.pattern (triplePatternLibrary.pilot 1 j))
      (c.length • z.centre S n true) (c.length * cell S n) := by
    rw [← StageLayout.center_trialTerminal hn c S z]
    exact StageTemplates.pilot_dilated c S hd _ _ _
  have hEntry (direct : Bool) (hAlt : z.alternative direct) (j : Fin 10) :
      Dilated (shapes c S hd ((Q.entrance direct).entry j))
        (triplePatternLibrary.pattern (triplePatternLibrary.pilot 0 j))
        (c.length • z.centre S n direct) (c.length * cell S n) := by
    rw [← StageLayout.center_trialEntrance hn c S z direct hAlt]
    exact StageTemplates.pilot_dilated c S hd _ _ _
  refine ⟨printed_mono triplePatternLibrary.positive.le hBound (printed_of_dilated ?_
    (triplePatternLibrary.rigid 1) hEnd),
    fun direct hAlt => printed_mono triplePatternLibrary.positive.le hBound (printed_of_dilated ?_
      (triplePatternLibrary.rigid 0) (hEntry direct hAlt))⟩
  · intro i j h
    exact congrArg Prod.snd ((StageLayout.trialAddress hn z).injective h)
  · intro i j h
    exact congrArg Prod.snd ((StageLayout.trialAddress hn z).injective h)

/-- Both alternatives and the joint terminal use the same smooth means,
with unoccupied addresses assigned zero throughout. -/
theorem trial_cells_lighting (hn : 4 ≤ n) (hS : 0 < S) (z : Check)
    (hInput : ∀ s, (openAt s (offer s S n)).input = StageLayout.origin s)
    (entranceDials : ∀ direct, Dials modes (StageLayout.pilot (StageLayout.trialEntranceCenter hn z direct) 0))
    (terminalDials : Dials modes (StageLayout.pilot (StageLayout.trialTerminalCenter hn z) 1)) :
    let Q := trialGrid (S := S) hn z entranceDials terminalDials
    trialLighting T z S n control Q (trialMeans hn z S) ∧
      trialCells T library z (StageLayout.side (z.site.trial == .sender)) Q S n := by
  intro Q
  have hp := trialPrinted hd hn z entranceDials terminalDials
  refine ⟨⟨trialMeans_smooth hn hS z, ?_, hp.1, (tags_bounded.choose_spec.2.2 z none).trans tag_bound,
    pilotSwitch_valid _ _ (cell_pos hn hS), fun direct hAlt => ?_⟩, ?_⟩
  · intro t _ k hOutside
    unfold trialMeans
    apply Finset.sum_eq_zero
    rintro ⟨r, j⟩ _
    apply ite_eq_right
    intro h
    cases r with
    | none => exact hOutside true (trialDirect_alternative z) (Or.inr ⟨j, h.1⟩)
    | some direct => exact hOutside direct h.2 (Or.inl ⟨j, h.1⟩)
  · refine ⟨hp.2 direct hAlt, StageLayout.trial_dials_separated hn z entranceDials terminalDials
      (entrySwitch z S n) (endSwitch z S n) direct, (tags_bounded.choose_spec.2.2 z (some direct)).trans tag_bound,
      pilotSwitch_valid _ _ (cell_pos hn hS), fun t _ => ⟨?_, fun j => ?_⟩⟩
    · have hSlew := pilotSwitch_scaled_slew.choose_spec.2
      have h1 := hSlew z.site.accept (z.whenOffered S n direct) (S*t) S n hS (by omega : 0 < n)
      have h2 := hSlew true (z.whenRead S n .second) (S*t) S n hS (by omega : 0 < n)
      refine (add_le_add h1 h2).trans ?_
      rw [← add_mul, ← two_mul]
      exact mul_le_mul_of_nonneg_right switch_bound (Nat.cast_nonneg _)
    · exact ⟨trialMeans_at hn z S t (some direct) j hAlt, trialMeans_at hn z S t none j trivial⟩
  · exact StagePlacement.trial_cells hd install openAt (fun s => mainSourceSwitch s S n)
      triggers hn z hInput entranceDials terminalDials (entrySwitch z S n) (endSwitch z S n)

private theorem common_meter (a : Shear c) (B : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary B b) (p : StageCenter n) (preset : Fin 3) :
    ∃ P : LabJointPilotMeters modes (StageLayout.pilot p preset),
      P.coupling = (labWorkingGauge_exists a B b hBoundary modes).choose ∧
      ∀ g : ValidAmp, P.ordinary.law (B.displacement g B.vac) =
        labPilotCoherentLaw (modes.q ∘ StageLayout.pilot p preset) g :=
  labWorkingGauge_jointPilotMeters a B b hBoundary modes _ _
    (labWorkingGauge_exists a B b hBoundary modes).choose_spec

/-- All physical dial instruments use the same gauge on both working
quadratures. Equal centres and presets use the same meter in every setting. -/
def pilotMeters (a : Shear c) (B : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary B b) (p : StageCenter n) (preset : Fin 3) :
    LabJointPilotMeters modes (StageLayout.pilot p preset) :=
  (common_meter a B b hBoundary p preset).choose

theorem pilotMeters_gauge (a : Shear c) (B : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary B b) (p : StageCenter n) (preset : Fin 3) :
    (pilotMeters (modes := modes) a B b hBoundary p preset).coupling =
      (labWorkingGauge_exists a B b hBoundary modes).choose :=
  (common_meter (modes := modes) a B b hBoundary p preset).choose_spec.1

theorem pilotMeters_ordinary_law (a : Shear c) (B : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary B b) (p : StageCenter n) (preset : Fin 3) (g : ValidAmp) :
    (pilotMeters (modes := modes) a B b hBoundary p preset).ordinary.law (B.displacement g B.vac) =
      labPilotCoherentLaw (modes.q ∘ StageLayout.pilot p preset) g :=
  (common_meter (modes := modes) a B b hBoundary p preset).choose_spec.2 g

/-- Recover the canonical main layout from the fixed meters, with the actual
main switch and mean fields already installed for use by the clock. -/
def measuredMainLayout (a : Shear c) (B : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary B b) (s : Program) : MainPilotLayout T s n :=
  (StageLayout.mainPilotLayout (shapes := shapes c S hd) (install := install) (openAt := openAt)
    (label := mainTag) (switch := fun s => mainSourceSwitch s S n) (triggers := triggers) s
    (pilotMeters a B b hBoundary (StageLayout.sourceCenter s) 0).physical
    (pilotMeters a B b hBoundary (StageLayout.readCenter s) 1).physical
    (fun i => (pilotMeters a B b hBoundary (.inl i) 2).physical)
    (pilotSwitch true (terminal s S n .second) (cell S n)) (fun _ _ => 0)).withLighting S

theorem measured_main_geometry (hn : 4 ≤ n) (hS : 0 < S)
    (hInput : ∀ s, (openAt s (offer s S n)).input = StageLayout.origin s)
    (a : Shear c) (B : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = a.boundary B b)
    (s : Program) :
    let Q := (measuredMainLayout hd install openAt triggers a B b hBoundary s).grid
    Q.last = (T).output s ∧ library.grid T S n s Q ∧ marked T S n s Q ∧
      stencil Q (Lab.wiring T S n) (shapes c S hd) s S control ∧
      lighting Q s S control ((T).label s) ((T).switch s) :=
  main_grid_lighting hd install openAt triggers hn hS hInput s
    (measuredMainLayout hd install openAt triggers a B b hBoundary s) rfl

/-- The trial grid reads the same physical preset meters as the main layout. -/
def measuredTrialGrid (hn : 4 ≤ n) (a : Shear c) (B : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary B b) (z : Check) : TrialGrid modes :=
  trialGrid (S := S) hn z
    (fun direct => (pilotMeters a B b hBoundary (StageLayout.trialEntranceCenter hn z direct) 0).physical)
    (pilotMeters a B b hBoundary (StageLayout.trialTerminalCenter hn z) 1).physical

theorem measured_trial_geometry (hn : 4 ≤ n) (hS : 0 < S)
    (hInput : ∀ s, (openAt s (offer s S n)).input = StageLayout.origin s)
    (a : Shear c) (B : Sectors x.H) (b : WhiteBasis) (hBoundary : x.θ.boundary = a.boundary B b)
    (z : Check) :
    let Q := measuredTrialGrid (modes := modes) (S := S) hn a B b hBoundary z
    trialLighting T z S n control Q (trialMeans hn z S) ∧
      trialCells T library z (StageLayout.side (z.site.trial == .sender)) Q S n :=
  trial_cells_lighting hd install openAt triggers hn hS z hInput _ _

end QG.Scalar.Measurements.Laboratory.StageLighting
