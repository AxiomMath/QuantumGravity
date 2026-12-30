import QG.Scalar.Laboratory.Communication.Offers.TrialEntry

/-! Both independent writer bits of the actual paired supplementary trial. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Recognition
open private port_transfer_separated from QG.Scalar.Laboratory.Communication.Offers.StageActions
open private held_transfer_disjoint from QG.Scalar.Laboratory.Communication.Offers.HeldRelay
open private ordinaryWordMap wordCoefficient classicalTerminalOccupation ordinaryTerminal_basis
  classicalFirst_readied pressed_ready from QG.Scalar.Laboratory.Controls.LabTerminalClassical

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {D : Ordinary A}
  {S ε : ℝ} {y : Means (StageIndex n)} {z : Check}

def trialPairedSource (n : ℕ) (z : Check) (direct : Bool) : Rails (StageIndex n) :=
  if direct then (StageLayout.wiring n).port z.site .entry else trialSide n z

/-- First uses the site's writer bit. Second independently uses the
check's second bit, even when the first action was disabled. -/
def trialPairedEvolution (z : Check) (V₁ V₂ : Unitary x.H x.H) (k : Use) (u : x.H.E) : x.H.E :=
  let first := if z.site.writer then V₁ u else u
  match k with
  | .entry => u
  | .first => first
  | .second => if z.second then V₂ first else first

private theorem trial_nominal_read (z : Check) (hS : 0 < S) (k : Use) :
    |z.whenRead S n k - z.whenRead S n k| ≤ window S n := by
  rw [sub_self, abs_zero]
  unfold window cell link
  positivity

/-- One implementation of each retained action works at all the paired
dates, for both entrance alternatives and the same common blank. -/
theorem gatePart_trial_paired_basis_actions (hz : z.port = .paired)
    (C : TrialColumnCircle D S ε y z) (hS : 0 < S) (hn : 4 ≤ n) (direct : Bool)
    {t : ℝ} (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (-1) u = u) :
    ∃ V₁ V₂ : Unitary x.H x.H,
      (z.site.writer = true → Canonical.Timing.does D V₁ (mainWriteStep (StageLayout.wiring n) z.site false)) ∧
      (z.second = true → Canonical.Timing.does D V₂ (mainWriteStep (StageLayout.wiring n) z.site true)) ∧
      ∀ k a, |a - z.whenRead S n k| ≤ window S n → ∀ {b : StageIndex n → ℕ},
      MainRailVacant b → ∀ (v : D.rem.E) (l : Lab.Letter),
        trialColumnAt G S t a (D.V b v) = trialPairedEvolution z V₁ V₂ k (D.V b v) ∧
        trialColumnAt G S t a (D.V (pressed (trialPairedSource n z direct) l b) v) =
          trialPairedEvolution z V₁ V₂ k (D.V (pressed ((StageLayout.wiring n).port z.site .entry) l b) v) := by
  obtain ⟨V₁, hV₁, hFirst⟩ := gatePart_trial_paired_write C hz hS hn false hG
  obtain ⟨V₂, hV₂, hSecond⟩ := gatePart_trial_paired_write C hz hS hn true hG
  refine ⟨V₁, V₂, hV₁, hV₂, fun k a ha b hb v l => ?_⟩
  have hEntry (a : ℝ) (ha : |a - z.whenRead S n .entry| ≤ window S n) :=
    gatePart_trial_paired_entry_basis C hz hS hn direct ht ha hG hInit hb v l
  have hMoveFirst (a : ℝ) (ha : |a - z.whenRead S n .first| ≤ window S n) (u : x.H.E) :
      trialColumnAt G S t a u =
        if z.site.writer then V₁ (trialColumnAt G S t (z.whenRead S n .entry) u)
        else trialColumnAt G S t (z.whenRead S n .entry) u :=
    hFirst _ a (trial_nominal_read z hS .entry) ha _
  have hMoveSecond (a : ℝ) (ha : |a - z.whenRead S n .second| ≤ window S n) (u : x.H.E) :
      trialColumnAt G S t a u =
        if z.second then V₂ (trialColumnAt G S t (z.whenRead S n .first) u)
        else trialColumnAt G S t (z.whenRead S n .first) u :=
    hSecond _ a (trial_nominal_read z hS .first) ha _
  cases k
  · exact ⟨(hEntry a ha).2.1, (hEntry a ha).2.2.1⟩
  · rw [hMoveFirst a ha, hMoveFirst a ha, (hEntry _ (trial_nominal_read z hS .entry)).2.1]
    unfold trialPairedSource
    rw [(hEntry _ (trial_nominal_read z hS .entry)).2.2.1]
    exact ⟨rfl,rfl⟩
  · rw [hMoveSecond a ha, hMoveSecond a ha]
    simp only [hMoveFirst _ (trial_nominal_read z hS .first),
      (hEntry _ (trial_nominal_read z hS .entry)).2.1, trialPairedSource,
      (hEntry _ (trial_nominal_read z hS .entry)).2.2.1, trialPairedEvolution, and_self]

/-- The location of the pressed word after actual coherent paired gates. -/
def trialPairedLayer (z : Check) (k : Use) : Use :=
  match k with
  | .entry => .entry
  | .first => if z.site.writer then .first else .entry
  | .second => if z.site.writer then if z.second then .second else .first else .entry

private theorem trialPortDisjoint (z : Check) {i j : Use} (h : i ≠ j) :
    separate ((StageLayout.wiring n).port z.site i) ((StageLayout.wiring n).port z.site j) :=
  (port_transfer_separated (n := n) z.site h).2.2

private theorem trialOtherQuantumRead (z : Check) {i j : Use} (h : i ≠ j)
    {b : StageIndex n → ℕ} (hb : MainRailVacant b) (l : Lab.Letter) :
    quantumRead ((StageLayout.wiring n).port z.site j) (pressed ((StageLayout.wiring n).port z.site i) l b) =
      recorded .first (0,0) := by
  let M := (StageLayout.wiring n).port z.site
  have hLive : live (M j) := (StageLayout.joins z.site).2.1 j
  have hVac (t k : Bool) : pressed (M i) l b (M j t k) = 0 := by
    have hOffRail : M j t k ∉ range (Function.uncurry (M i)) :=
      fun hm => disjoint_left.mp (trialPortDisjoint z h) hm ⟨(t,k), rfl⟩
    rw [QG.Scalar.Laboratory.labPressed_apply_off_rails (M i) l b hOffRail]
    exact hb.port z.site j t k
  have hZero := trialPressed_zero (M j) hLive _ hVac
  have hReport := QG.Scalar.Laboratory.labQuantumRead_pressed (M j) hLive (0,0) _ hVac
  rwa [hZero] at hReport

/-- Both coherent writer bits have their literal effect. A second-only
transfer moves blanks and leaves the entry letter alone. The reported
word matches `wanted` at every actual read port. -/
theorem gatePart_trial_paired_coherent (hz : z.port = .paired) (hc : z.site.coherent = true)
    (C : TrialColumnCircle D S ε y z) (hS : 0 < S) (hn : 4 ≤ n) (direct : Bool)
    {t a : ℝ} (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    {k : Use} (ha : |a - z.whenRead S n k| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (-1) u = u)
    {b : StageIndex n → ℕ} (hb : MainRailVacant b) (v : D.rem.E) (l : Lab.Letter) :
    let M := (StageLayout.wiring n).port z.site
    let d := pressed (M (trialPairedLayer z k)) l b
    trialColumnAt G S t a (D.V b v) = D.V b v ∧
      trialColumnAt G S t a (D.V (pressed (trialPairedSource n z direct) l b) v) = D.V d v ∧
      quantumRead (M k) d = recorded .first
        (if k = .entry ∨ z.site.writer = true ∧ (k = .first ∨ z.second = true) then l else (0,0)) := by
  obtain ⟨V₁, V₂, hV₁, hV₂, hDates⟩ := gatePart_trial_paired_basis_actions hz C hS hn direct ht hG hInit
  obtain ⟨hBlank, hPress⟩ := hDates k a ha hb v l
  let M := (StageLayout.wiring n).port z.site
  have hLive (p : Use) : live (M p) := (StageLayout.joins z.site).2.1 p
  have hFirst (hw : z.site.writer = true) : Canonical.Timing.does D V₁ (.transfer (M .entry) (M .first)) := by
    simpa [mainWriteStep, hc] using hV₁ hw
  have hSecond (hs : z.second = true) : Canonical.Timing.does D V₂ (.transfer (M .first) (M .second)) := by
    simpa [mainWriteStep, hc] using hV₂ hs
  have hVacFirst (hw : z.site.writer = true) : V₁ (D.V b v) = D.V b v :=
    gateTransfer_vacant V₁ _ _ (hLive _) (hLive _) (trialPortDisjoint z (by decide : Use.entry ≠ .first))
      (hFirst hw) b (hb.port z.site .entry) (hb.port z.site .first) v
  have hVacSecond (hs : z.second = true) : V₂ (D.V b v) = D.V b v :=
    gateTransfer_vacant V₂ _ _ (hLive _) (hLive _) (trialPortDisjoint z (by decide : Use.first ≠ .second))
      (hSecond hs) b (hb.port z.site .first) (hb.port z.site .second) v
  have hPressFirst (hw : z.site.writer = true) :
      V₁ (D.V (pressed (M .entry) l b) v) = D.V (pressed (M .first) l b) v :=
    (QG.Scalar.Laboratory.labOrdinaryTransfer_terminal D V₁ _ _ (hLive _) (hLive _)
      (trialPortDisjoint z (by decide : Use.entry ≠ .first)) (hFirst hw)
      b v (hb.port z.site .entry) (hb.port z.site .first) l).1
  have hPressSecond (hs : z.second = true) :
      V₂ (D.V (pressed (M .first) l b) v) = D.V (pressed (M .second) l b) v :=
    (QG.Scalar.Laboratory.labOrdinaryTransfer_terminal D V₂ _ _ (hLive _) (hLive _)
      (trialPortDisjoint z (by decide : Use.first ≠ .second)) (hSecond hs)
      b v (hb.port z.site .first) (hb.port z.site .second) l).1
  have hKeep (hs : z.second = true) :
      V₂ (D.V (pressed (M .entry) l b) v) = D.V (pressed (M .entry) l b) v := by
    have hDis : Disjoint (gateSlots (.transfer (M .first) (M .second))) (range (Function.uncurry (M .entry))) :=
      held_transfer_disjoint _ _ _ (trialPortDisjoint z (by decide : Use.first ≠ .entry))
        (trialPortDisjoint z (by decide : Use.second ≠ .entry))
    let P := QG.Scalar.Laboratory.labPressedWriter D.toColumns (M .entry) (hLive .entry) l
    have hC := pressedWriter_does_commute D (M .entry) (hLive .entry) l (hSecond hs) hDis
    have h := DFunLike.congr_fun hC.eq (D.V b v)
    change V₂ (P (D.V b v)) = P (V₂ (D.V b v)) at h
    rw [hVacSecond hs] at h
    simpa only [P, QG.Scalar.Laboratory.labPressedWriter_apply] using h
  have hSame (p : Use) : quantumRead (M p) (pressed (M p) l b) = recorded .first l :=
    QG.Scalar.Laboratory.labQuantumRead_pressed _ (hLive p) l b (hb.port z.site p)
  rw [hBlank, hPress]
  cases k <;> cases hw : z.site.writer <;> cases hs : z.second <;>
    simp [trialPairedEvolution, trialPairedLayer, M, hw, hs, hVacFirst, hVacSecond, hPressFirst,
      hPressSecond, hKeep, hSame, trialOtherQuantumRead z (hb := hb) (l := l) (by decide : Use.entry ≠ .first),
      trialOtherQuantumRead z (hb := hb) (l := l) (by decide : Use.entry ≠ .second),
      trialOtherQuantumRead z (hb := hb) (l := l) (by decide : Use.first ≠ .second)] at *

/-- Without the first detector a second-only copy is idle even on the
pressed entry word. Both records stay ready at all paired read dates. -/
theorem gatePart_trial_paired_classical_disabled (hz : z.port = .paired)
    (hc : z.site.coherent = false) (hw : z.site.writer = false)
    (C : TrialColumnCircle D S ε y z) (hS : 0 < S) (hn : 4 ≤ n) (direct : Bool)
    {t a : ℝ} (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    {k : Use} (ha : |a - z.whenRead S n k| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (-1) u = u)
    {b : StageIndex n → ℕ} (hb : MainRailVacant b) (hReady : TrialRecordsVacant z b)
    (v : D.rem.E) (l : Lab.Letter) :
    let d := pressed ((StageLayout.wiring n).port z.site .entry) l b
    trialColumnAt G S t a (D.V b v) = D.V b v ∧
      trialColumnAt G S t a (D.V (pressed (trialPairedSource n z direct) l b) v) = D.V d v ∧
      readPair ((StageLayout.wiring n).memories z.site) d = some (none,none) := by
  obtain ⟨V₁, V₂, _, hV₂, hDates⟩ := gatePart_trial_paired_basis_actions hz C hS hn direct ht hG hInit
  obtain ⟨hBlank, hPress⟩ := hDates k a ha hb v l
  let M := (StageLayout.wiring n).port z.site .entry
  let R := (StageLayout.wiring n).memories z.site
  have hDis := (StageLayout.joins (n := n) z.site).2.2.2.1 .entry
  have hReady' : ∀ k j, ready (R k j) (pressed M l b) :=
    pressed_ready M R hDis ⟨hb.port z.site .entry, hReady⟩ _
  have hCopy (hs : z.second = true) : Canonical.Timing.does D V₂ (.copy R) := by
    simpa [mainWriteStep, hc, R] using hV₂ hs
  have hVac (hs : z.second = true) : V₂ (D.V b v) = D.V b v :=
    trialCopy_ready V₂ R (hCopy hs) b (hReady false) v
  have hKeep (hs : z.second = true) : V₂ (D.V (pressed M l b) v) = D.V (pressed M l b) v :=
    trialCopy_ready V₂ R (hCopy hs) _ (hReady' false) v
  refine ⟨?_, ?_, (QG.Scalar.Laboratory.labRecordRead_ready hReady').1⟩
  · rw [hBlank]
    cases k <;> cases hs : z.second <;> simp [trialPairedEvolution, hw, hs, hVac]
  · rw [hPress]
    cases k <;> cases hs : z.second <;> simp [trialPairedEvolution, hw, hs, hKeep, M]

/-- With a first detector, the paired basis word realizes exactly the
classical terminal occupation family. The second bit selects which
occupation is read, including a held first record at a second date. -/
theorem gatePart_trial_paired_classical_enabled (hz : z.port = .paired)
    (hc : z.site.coherent = false) (hw : z.site.writer = true)
    (C : TrialColumnCircle D S ε y z) (hS : 0 < S) (hn : 4 ≤ n) (direct : Bool)
    {t a : ℝ} (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    (second : Bool) (ha : |a - z.whenRead S n (if second then .second else .first)| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (-1) u = u)
    {b : StageIndex n → ℕ} (hb : MainRailVacant b) (hReady : TrialRecordsVacant z b)
    (v : D.rem.E) (l : Lab.Letter) :
    let M := (StageLayout.wiring n).port z.site .entry
    let R := (StageLayout.wiring n).memories z.site
    let copied := second && z.second
    let output := fun r : Lab.Letter => classicalTerminalOccupation R copied l (pressed M r b)
    trialColumnAt G S t a (∑ r, wordCoefficient z.site l r • D.V (pressed (trialPairedSource n z direct) r b) v) =
      ∑ r, wordCoefficient z.site l r • D.V (output r) v ∧
    ∀ r, readPair R (output r) = recorded (if copied then .second else .first) l := by
  dsimp only
  obtain ⟨V₁, V₂, hV₁, hV₂, hDates⟩ := gatePart_trial_paired_basis_actions hz C hS hn direct ht hG hInit
  let M := (StageLayout.wiring n).port z.site .entry
  let R := (StageLayout.wiring n).memories z.site
  have hLive : live M := (StageLayout.joins z.site).2.1 .entry
  have hDis := (StageLayout.joins (n := n) z.site).2.2.2.1 .entry
  have hDistinct : Function.Injective (fun p : Bool × Bool × Fin 4 => R p.1 p.2.1 p.2.2) :=
    (StageLayout.joins z.site).2.2.1
  have hDet : Canonical.Timing.does D V₁ (.detect z.site.basis M R) := by
    simpa [mainWriteStep, hc, M, R] using hV₁ hw
  have hCopy (hs : second && z.second = true) : Canonical.Timing.does D V₂ (.copy R) := by
    have hSecond : z.second = true := by cases h : z.second <;> simp_all
    simpa [mainWriteStep, hc, R] using hV₂ hSecond
  have hExpansion := ordinaryTerminal_basis D M hLive R hDis z.site V₁ V₂ hDet
    (second && z.second) hCopy b ⟨hb.port z.site .entry, hReady⟩ l v
  constructor
  · rw [← hExpansion]
    simp only [trialColumnAt, ordinaryWordMap, sum_apply, smul_apply, LinearIsometry.coe_toContinuousLinearMap,
      map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro r _
    have hStep := (hDates _ a ha hb v r).2
    rw [trialColumnAt] at hStep
    rw [hStep]
    have hPress : QG.Scalar.Laboratory.labPressedWriter D.toColumns M hLive r (D.V b v) = D.V (pressed M r b) v :=
      QG.Scalar.Laboratory.labPressedWriter_apply D.toColumns M hLive r b v
    rw [hPress]
    cases second <;> cases hs : z.second <;>
      simp [trialPairedEvolution, QG.Scalar.Laboratory.labTerminalClassicalEvolution, hw, hs, M]
  · intro r
    have hReady' : ∀ k j, ready (R k j) (pressed M r b) :=
      pressed_ready M R hDis ⟨hb.port z.site .entry, hReady⟩ r
    obtain ⟨hFirst, hLast⟩ := classicalFirst_readied R hDistinct l (pressed M r b) hReady'
    cases h : second && z.second
    · exact (QG.Scalar.Laboratory.labRecordRead_first hFirst hLast).1
    · exact (QG.Scalar.Laboratory.labRecordCopy_second R hDistinct hFirst hLast).1

private theorem trialWordCoefficient_zero (s : Program) (r : Lab.Letter) :
    wordCoefficient s (0,0) r = if r = (0,0) then 1 else 0 := by
  obtain ⟨i,j⟩ := r
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp [wordCoefficient, decoderVector, hi, hj] <;> grind

/-- A rejected input leaves the common blank at opening. When the paired
detector is enabled, that blank records the zero letter, including the
copy only at an enabled second read. -/
theorem gatePart_trial_paired_classical_blank (hz : z.port = .paired)
    (hc : z.site.coherent = false) (hw : z.site.writer = true)
    (C : TrialColumnCircle D S ε y z) (hS : 0 < S) (hn : 4 ≤ n) (direct : Bool)
    {t a : ℝ} (ht : |t - z.whenOffered S n direct| ≤ 0.01 * cell S n)
    (second : Bool) (ha : |a - z.whenRead S n (if second then .second else .first)| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (-1) u = u)
    {b : StageIndex n → ℕ} (hb : MainRailVacant b) (hReady : TrialRecordsVacant z b)
    (v : D.rem.E) :
    let M := (StageLayout.wiring n).port z.site .entry
    let R := (StageLayout.wiring n).memories z.site
    let copied := second && z.second
    let output := classicalTerminalOccupation R copied (0,0) (pressed M (0,0) b)
    trialColumnAt G S t a (D.V b v) = D.V output v ∧
      readPair R output = recorded (if copied then .second else .first) (0,0) := by
  dsimp only
  have hLive : live (trialPairedSource n z direct) := by
    cases direct
    · exact StageLayout.rail_live _
    · exact (StageLayout.joins z.site).2.1 .entry
  have hVac (j k : Bool) : b (trialPairedSource n z direct j k) = 0 := by
    cases direct
    · exact hb _ j k
    · exact hb.port z.site .entry j k
  have hZero := trialPressed_zero (trialPairedSource n z direct) hLive b hVac
  have hSum (F : Lab.Letter → x.H.E) : (∑ r, wordCoefficient z.site (0,0) r • F r) = F (0,0) := by
    rw [Finset.sum_eq_single (0,0)]
    · simp [trialWordCoefficient_zero]
    · intro r _ hr
      simp [trialWordCoefficient_zero, hr]
    · simp
  obtain ⟨hColumn, hReport⟩ :=
    gatePart_trial_paired_classical_enabled hz hc hw C hS hn direct ht second ha hG hInit hb hReady v (0,0)
  rw [hSum, hSum, hZero] at hColumn
  exact ⟨hColumn, hReport (0,0)⟩

end QG.Scalar.Measurements.Laboratory
