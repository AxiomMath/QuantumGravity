import QG.Scalar.Laboratory.Communication.Offers.StageTemplates
import QG.Scalar.Measurements.Survey.Apparatus.PilotStencil
import QG.Scalar.Laboratory.Controls.PresetTags

/-! Canonical placement consequences of the common finite stage templates. -/

noncomputable section

open Set
open scoped Classical
open QG.ScalarModel QG.ScalarModel.Lab QG.Canonical.CellPatterns
open QG.Scalar.Laboratory QG.Geometry QG.Boson

namespace QG.Scalar.Measurements.Laboratory.StagePlacement

open StageTemplates
open private partialD_dilated from QG.Scalar.Measurements.Survey.Apparatus.PilotStencil
open private cellPullback cellPullback_apply from QG.Scalar.Laboratory.Controls.ScreenedPilot
open private MainWorkingRole.kind MainWorkingRole.kindFin from QG.Scalar.Laboratory.Controls.MainWorkingRoles

variable {n : ℕ} {c : Constants} {x : Realized c} {w : Field x} {S : ℝ}
variable (hd : 0 < c.length * cell S n)

/-- The physical Gaussian-station frame acts on the placed finite family. -/
theorem exists_stationAxes (hn : 4 ≤ n) (a : Shear c) (B : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary B b) :
    ∃ A : OscFrame w (StageIndex n), StationAxes A (c.length * cell S n) (shapes c S hd) := by
  apply stationFrame a B b hBoundary hd
  intro i j
  by_cases h : i = j <;> simpa [h] using shapes_orthonormal hn c S hd i j

private theorem scalarRail_dilated {f g : Slice} {p : Space3} {d : ℝ}
    (h : Dilated f g p d) (hSupport : SliceSupport g (Metric.ball 0 0.4))
    (hScalar : g.1 = 0 ∧ ∃ (v : Test) (i : Axis), HasCompactSupport v ∧ ∀ y, g.2 y = partialD v i y) :
    RailShape f false p d := by
  obtain ⟨hZero, v, i, hCompact, hDeriv⟩ := hScalar
  let A := d ^ (-3 / 2 : ℝ)
  let V : Space3 → ℝ := (A * d) • ((v : Space3 → ℝ) ∘ cellPullback p d h.1)
  have hV (y : Space3) : V y = (A * d) * v (d⁻¹ • (y - p)) := by
    simp [V, cellPullback_apply]
  have hK : HasCompactSupport V :=
    (hCompact.comp_homeomorph _).smul_left (f := fun _ => A * d)
  have hDiff : ContDiff ℝ (⊤ : ℕ∞) V := by
    rw [show V = fun y => (A * d) * v (d⁻¹ • (y - p)) from funext hV]
    exact contDiff_const.mul ((v.smooth ⊤).comp (by fun_prop))
  let u : Test := hK.toSchwartzMap hDiff
  refine ⟨?_, ?_, u, i, hK, fun y => ?_⟩
  · simpa [mul_comm d] using dilated_sliceSupport h hSupport
  · apply Subtype.ext
    funext i j
    ext y
    rw [(h.2 y).2 i j, hZero]
    simp
  · rw [partialD_dilated (f := u) (g := v) (p := p) (d := d) (A := A * d) hV,
      (h.2 y).1, hDeriv]
    rw [mul_assoc A d, mul_inv_cancel₀ h.1.ne', mul_one]

private def railNumber (r : StageRail n) (t b : Bool) : Fin (Fintype.card MainWorkingRole.Slot) :=
  Fintype.equivFin MainWorkingRole.Slot (railRole r t b).slot

private theorem railKind (r : StageRail n) (t b : Bool) : MainWorkingRole.kind (railRole r t b).slot = (t,b) := by
  rcases r with (i | side) | ⟨side, k⟩ <;> rfl

private def railCenter (r : StageRail n) : StageCenter n := addressCenter (.inl (r, false, false))

private theorem rail_dilated (r : StageRail n) (t b : Bool) :
    Dilated (shapes c S hd (StageLayout.rail r t b)) (workingRail t b (railNumber r t b))
      (StageLayout.center c S (railCenter r)) (c.length * cell S n) := by
  have h := shapes_dilated c S hd (.inl (r, t, b))
  rcases r with p | ⟨s, k⟩ <;>
    simpa only [template_rail, MainWorkingRole.template, railKind, StageLayout.rail,
      railNumber, railCenter, addressCenter] using h

private theorem rail_located (r : StageRail n) :
    located (shapes c S hd) (StageLayout.rail r) (StageLayout.center c S (railCenter r)) (c.length * cell S n) := by
  refine ⟨StageLayout.rail_live r, fun t b => ?_⟩
  have hs : SliceSupport (workingRail t b (railNumber r t b)) (Metric.ball 0 0.4) := by
    have ht := template_support (.inl (r, t, b))
    simpa only [template_rail, MainWorkingRole.template, railKind, railNumber] using ht
  have ht := rail_dilated hd r t b
  cases t
  · exact scalarRail_dilated ht hs (workingRail_spec false b (railNumber r false b)).2.1.2
  · have hKind := (workingRail_spec true b (railNumber r true b)).2
    exact dilated_tensorRailShape ht hs hKind.1.2.1 (screenForm_symm b) (hKind.2 rfl)

private theorem rail_working (r : StageRail n) :
    library.working (shapes c S hd) (StageLayout.rail r)
      (StageLayout.center c S (railCenter r)) (c.length * cell S n) := by
  refine workingRailLibrary_working MainWorkingRole.kindFin (railNumber r) (fun t b => ?_) (rail_dilated hd r)
  simp [MainWorkingRole.kindFin, railNumber, railKind]

private theorem center_station (i : Fin (n + 1)) :
    StageLayout.center c S (.inl i) = (((i.val : ℝ) * link S n * c.length) • axis 2) := by
  change c.length • (((i.val : ℝ) * link S n) • axis 2) = _
  rw [smul_smul, mul_comm c.length]

private theorem location_station (i : ℕ) (hi : i ≤ n) :
    located (shapes c S hd) (StageLayout.station i) (((i : ℝ) * link S n * c.length) • axis 2)
      (c.length * cell S n) := by
  let j : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  change located (shapes c S hd) (StageLayout.station j.val) _ _
  rw [StageLayout.station_val, ← center_station (c := c) (S := S) j]
  exact rail_located hd (.inl (.inl j))

private theorem working_station (i : ℕ) (hi : i ≤ n) :
    library.working (shapes c S hd) (StageLayout.station i) (((i : ℝ) * link S n * c.length) • axis 2)
      (c.length * cell S n) := by
  let j : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
  change library.working (shapes c S hd) (StageLayout.station j.val) _ _
  rw [StageLayout.station_val, ← center_station (c := c) (S := S) j]
  exact rail_working hd (.inl (.inl j))

private theorem writer_dilated (hn : 4 ≤ n) (s : Program) (k b : Bool) (i : Fin 4) :
    Dilated (shapes c S hd ((StageLayout.wiring n).memories s k b i))
      (MainWorkingRole.write (n := n) k b i).template (c.length • readPoint s S) (c.length * cell S n) := by
  have h := shapes_dilated c S hd (.inr (.inl (s.trial == .sender, k, b, i)))
  simp only [template_writer] at h
  rw [← StageLayout.center_read (by omega : 0 < n)]
  exact h

private theorem writer_shape (hn : 4 ≤ n) (s : Program) (k b : Bool) (i : Fin 4) :
    RailShape (shapes c S hd ((StageLayout.wiring n).memories s k b i)) true
      (c.length • readPoint s S) (c.length * cell S n) := by
  let r := MainWorkingRole.write (n := n) k b i
  have hs : SliceSupport r.template (Metric.ball 0 0.4) := by rw [MainWorkingRole.template_mem]; exact library.compact _
  have hKind := (workingRail_spec true b (Fintype.equivFin MainWorkingRole.Slot r.slot)).2
  exact dilated_tensorRailShape (writer_dilated hd hn s k b i) hs hKind.1.2.1 (screenForm_symm b) (hKind.2 rfl)

private theorem origin_rail (s : Program) :
    ∃ r : StageRail n, StageLayout.origin s = StageLayout.rail r ∧ railCenter r = StageLayout.sourceCenter s := by
  cases hs : s.trial
  · exact ⟨.inl (.inl 0), by simp only [StageLayout.origin, hs]; rfl, by simp only [StageLayout.sourceCenter, hs]; rfl⟩
  · exact ⟨.inr (true, StageLayout.portIndex .entry), by simp only [StageLayout.origin, hs]; rfl,
      by simp only [StageLayout.sourceCenter, hs]; rfl⟩
  · exact ⟨.inr (false, StageLayout.portIndex .entry), by simp only [StageLayout.origin, hs]; rfl,
      by simp only [StageLayout.sourceCenter, hs]; rfl⟩
  · exact ⟨.inl (.inr false), by simp only [StageLayout.origin, hs]; rfl,
      by simp only [StageLayout.sourceCenter, hs]; rfl⟩

private theorem center_source (hn : 4 ≤ n) (s : Program) :
    StageLayout.center c S (StageLayout.sourceCenter (n := n) s) = c.length • sourcePoint s S n :=
  StageLayout.center_main (by omega : 0 < n) c S s .source

theorem paired_side_placement (hn : 4 ≤ n) (z : QG.Canonical.Timing.Check) (hz : z.port = .paired) :
    let J := StageLayout.side (n := n) (z.site.trial == .sender)
    let p := c.length • z.centre S n false
    located (shapes c S hd) J p (c.length * cell S n) ∧
      library.working (shapes c S hd) J p (c.length * cell S n) ∧ separate J (StageLayout.stage z.site) := by
  have hAlt := (trialIndirect_alternative_iff z).2 (Or.inr hz)
  rw [← StageLayout.center_trialEntrance hn c S z false hAlt]
  have hCenter : StageLayout.trialEntranceCenter hn z false = .inr (z.site.trial == .sender) := by
    have hne : z.port ≠ .standby := by rw [hz]; decide
    simp [StageLayout.trialEntranceCenter, hne]
  rw [hCenter]
  exact ⟨rail_located hd (.inl (.inr _)), rail_working hd (.inl (.inr _)), StageLayout.side_stage_separate _⟩

variable {modes : OscFrame w (StageIndex n)}
variable (install : Program → State x.H) (openAt : Program → ℝ → Opening modes)
  (switch : Program → ℝ → ℝ)
  (triggers : Program → Instrument x.H x.H (ℕ × (ℕ → ℝ)) (ℕ × (ℕ → ℝ)))

local notation "T" => StageLayout.installation n modes (shapes c S hd) install openAt mainTag switch triggers

/-- With the offer's actual input at the announced address, the working-bank
checks follow from the fixed placements and the disjoint tag assignment. -/
theorem library_installed (hn : 4 ≤ n)
    (hInput : ∀ s t, |t - offer s S n| ≤ 0.01 * cell S n → (openAt s t).input = StageLayout.origin s) :
    library.installed T S n := by
  refine ⟨extraTag_separate, StageLayout.stage_writers_disjoint, working_station hd,
    fun s => ⟨?_, fun k => ?_, fun j b i => ?_, fun t ht => ?_⟩⟩
  · rw [← StageLayout.center_read (by omega : 0 < n)]
    exact rail_working hd (.inl (.inl (StageLayout.readRelay (s.trial == .sender))))
  · rw [← StageLayout.center_read (by omega : 0 < n)]
    exact rail_working hd (.inr (s.trial == .sender, StageLayout.portIndex k))
  · refine ⟨(Fintype.equivFin MainWorkingRole.Slot (MainWorkingRole.write (n := n) j b i).slot).natAdd 34, ?_⟩
    rw [← MainWorkingRole.template_mem]
    exact writer_dilated hd hn s j b i
  · obtain ⟨r, hr, hc⟩ := origin_rail (n := n) s
    rw [← center_source hn s, ← hc]
    change library.working (shapes c S hd) ((openAt s t).input) _ _
    rw [hInput s t ht, hr]
    exact rail_working hd r

/-- The frame and fixed placements supply `Addressed` once the actual
opening respects the installed input, pilot bank, and smooth switch. -/
theorem addressed (hn : 4 ≤ n)
    (hAxes : StationAxes modes (c.length * cell S n) (shapes c S hd))
    (hSmooth : ∀ s (k : ℕ), ContDiff ℝ k (switch s))
    (hOpening : ∀ s t, |t - offer s S n| ≤ 0.01 * cell S n →
      (openAt s t).input = StageLayout.origin s ∧
      (openAt s t).pilots = Set.range (StageLayout.inputPilot s) ∧ switch s t = if s.accept then 1 else 0) :
    Addressed T S n := by
  refine ⟨hAxes, location_station hd, fun s => ⟨rfl, ?_, fun _ => ?_, fun k => ?_,
    StageLayout.writers_injective _, writer_shape hd hn s, fun i hi => ?_, hSmooth s, fun t ht => ?_⟩⟩
  · apply stationAxes_local hAxes
    rintro _ ⟨j, rfl⟩
    have hs := shapes_support c S hd (.inr (.inr (StageLayout.readCenter s, 1, j)))
    simp only [addressCenter, StageLayout.center_read (by omega : 0 < n) c S s] at hs
    have hB := Metric.ball_subset_ball (x := c.length • readPoint s S)
      (show 0.4 * (c.length * cell S n) ≤ c.length * cell S n by linarith)
    exact ⟨hs.1.trans hB, fun a b => (hs.2 a b).trans hB⟩
  · rw [← StageLayout.center_read (by omega : 0 < n)]
    exact rail_located hd (.inl (.inl (StageLayout.readRelay (s.trial == .sender))))
  · rw [← StageLayout.center_read (by omega : 0 < n)]
    exact rail_located hd (.inr (s.trial == .sender, StageLayout.portIndex k))
  · constructor
    · have h : triplePatternLibrary.pilotAt (shapes c S hd) (StageLayout.inputPilot s)
          (c.length • sourcePoint s S n) (c.length * cell S n) :=
        ⟨0, fun j => main_pilot_dilated hn c S hd s .source j⟩
      exact triplePatternLibrary_pilotAt_headShape h _ ⟨i, hi, rfl⟩
    · have h : triplePatternLibrary.pilotAt (shapes c S hd) (StageLayout.outputPilot s)
          (c.length • readPoint s S) (c.length * cell S n) :=
        ⟨1, fun j => main_pilot_dilated hn c S hd s .terminal j⟩
      exact triplePatternLibrary_pilotAt_headShape h _ ⟨i, hi, rfl⟩
  · obtain ⟨hI, hP, hS⟩ := hOpening s t ht
    refine ⟨?_, fun hLong => ?_, hP, hS⟩
    · obtain ⟨r, hr, hc⟩ := origin_rail (n := n) s
      rw [← center_source hn s, ← hc]
      change located (shapes c S hd) ((openAt s t).input) _ _
      rw [hI, hr]
      exact rail_located hd r
    · change (openAt s t).input = StageLayout.station 0
      rw [hI, StageLayout.station_zero, StageLayout.origin, hLong]

open private dilatedBall dilatedBall_disjoint workingRail_support workingRailRadius_pos
  workingRailRadius_le workingRail_physical_cap workingRail_pairwise workingRail_in_pocket
  pocket_clears_head from QG.Scalar.Laboratory.Controls.MainWorkingRails
open private workingAddress_eq readRelay_injective railRole_slot from QG.Scalar.Laboratory.Communication.Offers.StageTemplates

private abbrev WorkAddress (n : ℕ) := (StageRail n × Bool × Bool) ⊕ (Bool × Bool × Bool × Fin 4)

private def workAddress : WorkAddress n ↪ StageAddress n where
  toFun := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  inj' := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h))

private def workMode (a : WorkAddress n) : StageIndex n := stageIndex n (workAddress a)

private def workRole : WorkAddress n → MainWorkingRole n
  | .inl (r, t, b) => railRole r t b
  | .inr (_, j, b, i) => .write j b i

private def workNumber (a : WorkAddress n) : Fin (Fintype.card MainWorkingRole.Slot) :=
  Fintype.equivFin MainWorkingRole.Slot (workRole a).slot

private def workCenter (a : WorkAddress n) : StageCenter n := addressCenter (workAddress a)

private theorem workPlace (a : WorkAddress n) :
    Dilated (shapes c S hd (workMode a))
      (workingRail (MainWorkingRole.kind (workRole a).slot).1 (MainWorkingRole.kind (workRole a).slot).2 (workNumber a))
      (StageLayout.center c S (workCenter a)) (c.length * cell S n) := by
  rcases a with ⟨r, t, b⟩ | ⟨s, k, b, i⟩
  · have h := shapes_dilated c S hd (.inl (r, t, b))
    rw [template_rail] at h
    exact h
  · have h := shapes_dilated c S hd (.inr (.inl (s, k, b, i)))
    rw [template_writer] at h
    exact h

private def workBall (a : WorkAddress n) : Set Space3 :=
  dilatedBall (StageLayout.center c S (workCenter a)) (c.length * cell S n)
    (workingRailCenter (workNumber a)) (workingRailRadius (Fintype.card MainWorkingRole.Slot))

private theorem workBall_support (a : WorkAddress n) : SliceSupport (shapes c S hd (workMode a)) (workBall (c := c) (S := S) a) :=
  dilated_sliceSupport (workPlace hd a) (workingRail_support _ _ _)

private theorem workNumber_ne (hn : 4 ≤ n) {a b : WorkAddress n} (hc : workCenter a = workCenter b)
    (h : a ≠ b) : workNumber a ≠ workNumber b := by
  intro hSlot
  have hs := (Fintype.equivFin MainWorkingRole.Slot).injective hSlot
  rcases a with ⟨r, t, v⟩ | ⟨s, k, t, i⟩ <;> rcases b with ⟨q, u, d⟩ | ⟨s', k', t', i'⟩
  · exact h (congrArg Sum.inl (workingAddress_eq hn hc hs))
  · change (railRole r t v).slot = (MainWorkingRole.write (n := n) k' t' i').slot at hs
    rw [railRole_slot] at hs
    cases hs
  · change (MainWorkingRole.write (n := n) k t i).slot = (railRole q u d).slot at hs
    rw [railRole_slot] at hs
    cases hs
  · have he := readRelay_injective hn (Sum.inl.inj hc)
    exact h (congrArg Sum.inr (Prod.ext he (Sum.inr.inj hs)))

include hd in
private theorem workBall_pairwise (hn : 4 ≤ n) :
    Pairwise (fun a b : WorkAddress n => Disjoint (workBall (c := c) (S := S) a) (workBall (c := c) (S := S) b)) := by
  intro a b h
  by_cases hc : workCenter a = workCenter b
  · unfold workBall
    rw [hc]
    exact dilatedBall_disjoint _ hd (workingRail_pairwise (workNumber_ne hn hc h))
  · have hSep := StageLayout.center_separated hn c S hd hc
    exact Disjoint.mono (workingRail_physical_cap _ _ hd) (workingRail_physical_cap _ _ hd)
      (Metric.ball_disjoint_ball (by linarith))

include hd in
private theorem workBall_pilot (hn : 4 ≤ n) (a : WorkAddress n) (p : StageCenter n)
    (j : PilotHead triplePatternLibrary) :
    Disjoint (workBall (c := c) (S := S) a)
      (tripleMainHeadPacking.physicalBall (StageLayout.center c S p) (c.length * cell S n) j) := by
  by_cases hp : workCenter a = p
  · unfold workBall
    rw [hp]
    exact dilatedBall_disjoint _ hd ((pocket_clears_head j).mono_left (workingRail_in_pocket (workNumber a)))
  · have hSep := StageLayout.center_separated hn c S hd hp
    exact Disjoint.mono (workingRail_physical_cap _ _ hd) (tripleMainHeadPacking.physicalBall_cap _ hd j)
      (Metric.ball_disjoint_ball (by linarith))

private theorem role_mem_work (s : Program) (r : MainWorkingRole n) :
    MainWorkingRole.address (StageLayout.wiring n) s r ∈ Set.range workMode := by
  cases r with
  | source t b =>
    obtain ⟨r, hr, _⟩ := origin_rail (n := n) s
    change StageLayout.origin s t b ∈ _
    rw [hr]
    exact ⟨.inl (r, t, b), rfl⟩
  | relay i t b =>
    change StageLayout.station i.val t b ∈ _
    rw [StageLayout.station_val]
    exact ⟨.inl (.inl (.inl i), t, b), rfl⟩
  | stage t b => exact ⟨.inl (.inl (.inl (StageLayout.readRelay (s.trial == .sender))), t, b), rfl⟩
  | port k t b => exact ⟨.inl (.inr (s.trial == .sender, StageLayout.portIndex k), t, b), rfl⟩
  | write j b i => exact ⟨.inr (s.trial == .sender, j, b, i), rfl⟩

private theorem places_subset_work (s : Program) :
    places (StageLayout.wiring n) s n ⊆ Set.range workMode := by
  rw [← MainWorkingRole.range_address]
  rintro _ ⟨r, rfl⟩
  exact role_mem_work s r

private noncomputable def workChoice (k : StageIndex n) : WorkAddress n := by
  have : Nonempty (WorkAddress n) := ⟨.inl (.inl (.inl 0), false, false)⟩
  exact Function.invFun workMode k

private theorem workChoice_mode {k : StageIndex n} (hk : k ∈ Set.range workMode) :
    workMode (workChoice k) = k := by
  have : Nonempty (WorkAddress n) := ⟨.inl (.inl (.inl 0), false, false)⟩
  exact Function.invFun_eq hk

private def packedCenter (k : StageIndex n) : Space3 :=
  StageLayout.center c S (workCenter (workChoice k)) +
    (c.length * cell S n) • workingRailCenter (workNumber (workChoice k))

private def packedRadius (c : Constants) (S : ℝ) (n : ℕ) : ℝ :=
  c.length * cell S n * workingRailRadius (Fintype.card MainWorkingRole.Slot)

private theorem packed_support {k : StageIndex n} (hk : k ∈ Set.range workMode) :
    0 < packedRadius c S n ∧ packedRadius c S n < 0.4 * (c.length * cell S n) ∧
    SliceSupport (shapes c S hd k) (Metric.ball (packedCenter (c := c) (S := S) k) (packedRadius c S n)) := by
  refine ⟨mul_pos hd (workingRailRadius_pos _), ?_, ?_⟩
  · unfold packedRadius
    rw [mul_comm (c.length * cell S n)]
    exact mul_lt_mul_of_pos_right ((workingRailRadius_le _).trans_lt (by norm_num)) hd
  · have h := workBall_support hd (workChoice k)
    rwa [workChoice_mode hk] at h

include hd in
private theorem packed_pairwise (hn : 4 ≤ n) : (Set.range (workMode (n := n))).PairwiseDisjoint
    (fun k => Metric.ball (packedCenter (c := c) (S := S) k) (packedRadius c S n)) := by
  intro k hk l hl hne
  exact workBall_pairwise hd hn (fun h => hne ((workChoice_mode hk).symm.trans
    ((congrArg workMode h).trans (workChoice_mode hl))))

private theorem mainWorking (hn : 4 ≤ n)
    (hInput : ∀ s, (openAt s (offer s S n)).input = StageLayout.origin s) (s : Program) :
    MainWorkingPlacement tripleMainHeadPacking T s S (tripleMainPilotPreset (n := n)) := by
  have hw : Lab.wiring T S n = StageLayout.wiring n := StageLayout.installation_wiring hInput
  have hMap : places (Lab.wiring T S n) s n ⊆ Set.range workMode := by rw [hw]; exact places_subset_work s
  refine ⟨packedCenter, fun _ => packedRadius c S n, fun k hk => packed_support hd (hMap hk),
    fun k hk l hl hne => packed_pairwise hd hn (hMap hk) (hMap hl) hne, fun k _ v j => ?_⟩
  rw [← StageLayout.center_main (by omega : 0 < n) c S s v]
  exact workBall_pilot hd hn (workChoice k) _ (tripleMainPilotPreset v, j)

/-- The actual main addresses satisfy the library grid, simultaneous marking,
and full pilot stencil on the shared physical station family. -/
theorem main_grid (hn : 4 ≤ n)
    (hInput : ∀ s, (openAt s (offer s S n)).input = StageLayout.origin s)
    (s : Program) (L : MainPilotLayout T s n) (hAddress : L.address = StageLayout.mainAddress s) :
    library.grid T S n s L.grid ∧ marked T S n s L.grid ∧
      stencil L.grid (Lab.wiring T S n) (shapes c S hd) s S library.control := by
  have hDilation (v : MainPilotSite n) (j : Fin 10) :
      Dilated (shapes c S hd (L.pilot v j)) (triplePatternLibrary.pattern (triplePilotIndex (tripleMainPilotPreset v) j))
        (v.center c s S) (c.length * cell S n) := by
    simpa only [MainPilotLayout.pilot, hAddress] using main_pilot_dilated hn c S hd s v j
  have hWorking := mainWorking hd install openAt switch triggers hn hInput s
  obtain ⟨hGrid, hMarked⟩ := L.triple_grid_marked hDilation hWorking
  refine ⟨workingRailLibrary_grid_of_triple MainWorkingRole.kindFin L.grid hGrid, hMarked,
    L.stencil_of_library (D := triplePatternLibrary) tripleMainPilotPreset hDilation (fun v j => ?_)⟩
  rw [StageLayout.installation_wiring (label := mainTag) (switch := switch) (triggers := triggers) hInput]
  simp only [MainPilotLayout.pilot, hAddress]
  exact StageLayout.pilot_not_places _ _ _ s

private def trialPackedHead (j : TrialHead) : PilotHead triplePatternLibrary := (j.1.castAdd 1, j.2)

/-- The trial uses the same packed balls as the main library's first two presets. -/
def trialPacking : TrialHeadPacking where
  center j := tripleMainHeadPacking.center (trialPackedHead j)
  radius j := tripleMainHeadPacking.radius (trialPackedHead j)
  positive j := tripleMainHeadPacking.positive (trialPackedHead j)
  small j := tripleMainHeadPacking.small (trialPackedHead j)
  support j := by
    rw [← triplePatternLibrary_pilotOld]
    exact tripleMainHeadPacking.support (trialPackedHead j)
  separated j k h := tripleMainHeadPacking.separated (by
    intro he
    have h1 : j.1 = k.1 := Fin.ext (congrArg (fun j : PilotHead triplePatternLibrary => j.1.val) he)
    exact h (Prod.ext h1 (congrArg (fun j : PilotHead triplePatternLibrary => j.2) he)))

private theorem trialWorking_subset_work
    (hInput : ∀ s, (openAt s (offer s S n)).input = StageLayout.origin s) (z : QG.Canonical.Timing.Check) :
    trialWorking T z (StageLayout.side (z.site.trial == .sender)) S n ⊆ Set.range workMode := by
  have hw : Lab.wiring T S n = StageLayout.wiring n := StageLayout.installation_wiring hInput
  unfold trialWorking
  rw [hw]
  rintro _ (h | h)
  · exact places_subset_work z.site h
  · by_cases hz : z.port = .paired
    · rcases (show _ ∈ Set.range (Function.uncurry (StageLayout.side (n := n) (z.site.trial == .sender))) by
        simpa only [hz, ite_true] using h) with ⟨⟨t, b⟩, rfl⟩
      exact ⟨.inl (.inl (.inr (z.site.trial == .sender)), t, b), rfl⟩
    · simp only [hz, ite_false, Set.mem_empty_iff_false] at h

private theorem trialWorkingPlacement (hn : 4 ≤ n)
    (hInput : ∀ s, (openAt s (offer s S n)).input = StageLayout.origin s) (z : QG.Canonical.Timing.Check) :
    TrialWorkingPlacement trialPacking T z (StageLayout.side (z.site.trial == .sender)) S n := by
  have hMap := trialWorking_subset_work hd install openAt switch triggers hInput z
  refine ⟨packedCenter, fun _ => packedRadius c S n, fun k hk => packed_support hd (hMap hk),
    fun k hk l hl hne => packed_pairwise hd hn (hMap hk) (hMap hl) hne, fun direct hAlt k _ j => ?_⟩
  rcases j with ⟨j, h⟩
  fin_cases j
  · have hC := StageLayout.center_trialEntrance hn c S z direct hAlt
    change Disjoint _ (trialPacking.physicalBall (c.length • z.centre S n direct) _ (0, h))
    rw [← hC]
    exact workBall_pilot hd hn (workChoice k) _ (trialPackedHead (0, h))
  · have hC := StageLayout.center_trialTerminal hn c S z
    change Disjoint _ (trialPacking.physicalBall (c.length • z.centre S n true) _ (1, h))
    rw [← hC]
    exact workBall_pilot hd hn (workChoice k) _ (trialPackedHead (1, h))

/-- The calibration consumes the same shapes, modes, and working addresses,
with the direct and transverse entrance pilots and the true terminal preset. -/
theorem trial_cells (hn : 4 ≤ n) (z : QG.Canonical.Timing.Check)
    (hInput : ∀ s, (openAt s (offer s S n)).input = StageLayout.origin s)
    (entranceDials : ∀ direct, Dials modes (StageLayout.pilot (StageLayout.trialEntranceCenter hn z direct) 0))
    (terminalDials : Dials modes (StageLayout.pilot (StageLayout.trialTerminalCenter hn z) 1))
    (entranceSwitch : Bool → ℝ → ℝ) (terminalSwitch : ℝ → ℝ) :
    let L := StageLayout.trialDialLayout hn z entranceDials terminalDials entranceSwitch terminalSwitch
    QG.Canonical.Timing.trialCells T library z (StageLayout.side (z.site.trial == .sender)) (dualTrialGrid L z) S n := by
  intro L
  apply workingRailLibrary_trialCells_of_triple MainWorkingRole.kindFin
  apply triplePatternLibrary_trialCells_of_dual
  refine dualTrialGrid_trialCells («T» := (T)) L trialPacking z _ S n ?_ ?_ ?_ ?_ ?_
  · exact trial_terminal_dilated hn c S hd z
  · exact trial_entrance_dilated hn c S hd z
  · intro j
    exact StageLayout.pilot_not_trialWorking (label := mainTag) (switch := switch) (triggers := triggers) hInput _ _ _ z
  · intro direct _ j
    cases direct <;>
      exact StageLayout.pilot_not_trialWorking (label := mainTag) (switch := switch) (triggers := triggers) hInput _ _ _ z
  · exact trialWorkingPlacement hd install openAt switch triggers hn hInput z

end QG.Scalar.Measurements.Laboratory.StagePlacement
