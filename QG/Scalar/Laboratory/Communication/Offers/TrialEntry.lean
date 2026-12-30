import QG.Scalar.Laboratory.Communication.Offers.TrialTerminalWindows
import QG.Scalar.Laboratory.Communication.Offers.PressedTerminal
import QG.Scalar.Laboratory.Controls.LabFreshCalibration

/-! Supplementary opening and entry columns on the installed stage addresses. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Witness

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {D : Ordinary A}
  {S ε : ℝ} {y : Means (StageIndex n)} {z : Check}

/-- The transverse source used by the actual supplementary circle. -/
def trialSide (n : ℕ) (z : Check) : Rails (StageIndex n) :=
  StageLayout.side (z.site.trial == .sender)

abbrev TrialColumnCircle (D : Ordinary A) (S ε : ℝ) (y : Means (StageIndex n)) (z : Check) :=
  Canonical.Timing.Circle D S ε y
    ((z.steps (StageLayout.wiring n) (trialSide n z) S n).map Prod.fst)
    ((z.steps (StageLayout.wiring n) (trialSide n z) S n).map Prod.snd)

/-- Record rows for the selected supplementary preset share the vacant
working blank without constraining the pilot occupations. -/
def TrialRecordsVacant (z : Check) (b : StageIndex n → ℕ) : Prop :=
  ∀ k j, ready ((StageLayout.wiring n).memories z.site k j) b

/-- Pressing the null rail letter on vacant addresses fixes the column. -/
theorem trialPressed_zero (I : Rails (StageIndex n)) (hI : live I)
    (b : StageIndex n → ℕ) (hBlank : ∀ t k, b (I t k) = 0) :
    pressed I (0,0) b = b := by
  funext i
  by_cases hi : i ∈ range (Function.uncurry I)
  · obtain ⟨⟨t,k⟩, rfl⟩ := hi
    change pressed I (0,0) b (I t k) = b (I t k)
    rw [QG.Scalar.Laboratory.labPressed_apply_rail I hI, hBlank]
    cases t <;> cases k <;> decide
  · exact QG.Scalar.Laboratory.labPressed_apply_off_rails I (0,0) b hi

/-- A ready first record makes an independent second copy idle on this
entire column, even if the second gate is enabled. -/
theorem trialCopy_ready (V : Unitary x.H x.H) (M : Writers (StageIndex n))
    (hV : Canonical.Timing.does D V (.copy M))
    (b : StageIndex n → ℕ) (hBlank : ∀ j, ready (M false j) b) (v : D.rem.E) :
    V (D.V b v) = D.V b v := by
  exact (hV b v).trans (congrArg (fun a => D.V a v) (QG.Scalar.Laboratory.labRecordCopy_ready M hBlank))

/-- At a fresh offer, the accepted basis column carries the direct load
and the empty outer flag. The rejected column retains the original input
in the outer flag. For record inputs that distinguishes `some none` from
the empty outer flag. -/
theorem fresh_trial_basis_flags {β : Type} [Fintype β]
    {press : β → (StageIndex n → ℕ) → StageIndex n → ℕ}
    (o : Fresh A press) (accepted : Bool) (l : β) (b : StageIndex n → ℕ) (v : A.rem.E)
    (hAccept : o.accept (A.V b v) = if accepted then A.V b v else 0)
    (hReject : o.reject (A.V b v) = if accepted then 0 else A.V b v) :
    o.supply.enter l (A.V b v) =
      if accepted then o.split.pair (A.V (press l b) v) (ket none)
      else o.split.pair (A.V b v) (ket (some l)) := by
  have hZero (f : (Register (Option β)).E) : o.split.pair 0 f = 0 :=
    (pairWith o.split f).map_zero
  cases accepted <;> simp [o.offer, hAccept, hReject, o.doubles, hZero]

/-- Relative gate evolution starts after the fresh loading operation. -/
def trialColumnAt {x : Realized c} (G : ℝ → Unitary x.H x.H) (S t a : ℝ) (u : x.H.E) : x.H.E :=
  G (a/S) ((G (t/S)).symm u)

variable (C : TrialColumnCircle D S ε y z)

/-- Standby has the same vacant column at the two alternative openings
and the same pressed word at station one at every allowed entry date. -/
theorem gatePart_trial_standby_basis (hz : z.port = .standby) (hLocal : z.local)
    (hS : 0 < S) (hn : 4 ≤ n) (direct : Bool) {t a : ℝ}
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    (ha : |a - z.whenRead S n .entry| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (-1) u = u)
    {b : StageIndex n → ℕ} (hb : MainRailVacant b) (v : D.rem.E) (l : Lab.Letter) :
    G (t/S) (D.V b v) = D.V b v ∧
    trialColumnAt G S t a (D.V b v) = D.V b v ∧
    trialColumnAt G S t a (D.V (pressed (StageLayout.station (if direct then 1 else 0)) l b) v) =
      D.V (pressed (StageLayout.station 1) l b) v ∧
    quantumRead (StageLayout.station 1) (pressed (StageLayout.station 1) l b) = recorded .first l := by
  obtain ⟨V, hV, hOpen, hRead⟩ := gatePart_trial_standby C hz hLocal hS hn direct ht hG
  have hSep := StageLayout.station_separate (n := n) (i := 0) (j := 1) (by omega) (by omega) (by decide)
  have hVac := gateTransfer_vacant V _ _ (StageLayout.station_live 0) (StageLayout.station_live 1)
    hSep hV b (hb.station 0) (hb.station 1) v
  have hPress := QG.Scalar.Laboratory.labOrdinaryTransfer_terminal D V _ _ (StageLayout.station_live 0)
    (StageLayout.station_live 1) hSep hV b v (hb.station 0) (hb.station 1) l
  have hBlankOpen : G (t/S) (D.V b v) = D.V b v := by cases direct <;> simp [hOpen, hInit, hVac]
  refine ⟨hBlankOpen, ?_, ?_, hPress.2⟩
  · rw [trialColumnAt, hRead a ha, (G _).apply_symm_apply]
    cases direct
    · exact hVac
    · rfl
  · rw [trialColumnAt, hRead a ha, (G _).apply_symm_apply]
    cases direct
    · exact hPress.1
    · rfl

/-- In paired trials the transverse word crosses both original transfers.
The direct offer follows that same two-transfer blank staging. -/
theorem gatePart_trial_paired_entry_basis (hz : z.port = .paired)
    (hS : 0 < S) (hn : 4 ≤ n) (direct : Bool) {t a : ℝ}
    (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    (ha : |a - z.whenRead S n .entry| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (-1) u = u)
    {b : StageIndex n → ℕ} (hb : MainRailVacant b) (v : D.rem.E) (l : Lab.Letter) :
    G (t/S) (D.V b v) = D.V b v ∧
    trialColumnAt G S t a (D.V b v) = D.V b v ∧
    trialColumnAt G S t a (D.V (pressed (if direct then (StageLayout.wiring n).port z.site .entry else trialSide n z) l b) v) =
      D.V (pressed ((StageLayout.wiring n).port z.site .entry) l b) v ∧
    quantumRead ((StageLayout.wiring n).port z.site .entry)
      (pressed ((StageLayout.wiring n).port z.site .entry) l b) = recorded .first l := by
  obtain ⟨H, V, hH, hV, hOpen, hRead⟩ := gatePart_trial_paired C hz hS hn direct ht hG
  have hSide : live (trialSide n z) := StageLayout.rail_live _
  have hSB : ∀ j k, b (trialSide n z j k) = 0 := hb _
  have hHop := StageLayout.side_stage_separate (n := n) z.site
  have hLand := StageLayout.stage_port_separate (n := n) z.site .entry
  have hVacH := gateTransfer_vacant H _ _ hSide (StageLayout.rail_live _)
    hHop hH b hSB (hb.stage z.site) v
  have hVacV := gateTransfer_vacant V _ _ (StageLayout.rail_live _) (StageLayout.rail_live _)
    hLand hV b (hb.stage z.site) (hb.port z.site .entry) v
  have hPressH := (QG.Scalar.Laboratory.labOrdinaryTransfer_terminal D H _ _ hSide (StageLayout.rail_live _)
    hHop hH b v hSB (hb.stage z.site) l).1
  have hPressV := QG.Scalar.Laboratory.labOrdinaryTransfer_terminal D V _ _ (StageLayout.rail_live _) (StageLayout.rail_live _)
    hLand hV b v (hb.stage z.site) (hb.port z.site .entry) l
  have hBlankOpen : G (t/S) (D.V b v) = D.V b v := by cases direct <;> simp [hOpen, hInit, hVacH, hVacV]
  refine ⟨hBlankOpen, ?_, ?_, hPressV.2⟩
  · rw [trialColumnAt, hRead a ha, (G _).apply_symm_apply]
    cases direct
    · exact (congrArg V hVacH).trans hVacV
    · rfl
  · rw [trialColumnAt, hRead a ha, (G _).apply_symm_apply]
    cases direct
    · exact (congrArg V hPressH).trans hPressV.1
    · rfl

end QG.Scalar.Measurements.Laboratory
