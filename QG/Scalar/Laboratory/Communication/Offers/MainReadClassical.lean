import QG.Scalar.Laboratory.Communication.Offers.MainReadGate

/-! Physical classical reads of the ready record, a reached detector word,
and the zero word measured while the input remains on its holding rail. -/

noncomputable section

open Set ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Recognition
open private held_port_disjoint from QG.Scalar.Laboratory.Communication.Offers.HeldRelay
open private wordCoefficient classicalTerminalOccupation classicalTerminal_report
  ordinaryTerminal_basis ordinaryWordMap from QG.Scalar.Laboratory.Controls.LabTerminalClassical
open private labSupplyColumn labSupplyColumn_apply from QG.Scalar.Laboratory.Controls.LabOpeningSupply
open private trialWordCoefficient_zero from QG.Scalar.Laboratory.Communication.Offers.TrialPaired
open private trialRead_enabled_entries trialRead_idealWord_basis from QG.Scalar.Laboratory.Communication.Offers.TrialReadPaired

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {D : Ordinary A} {J : Unitary x.H x.H}
  {S ε : ℝ} {y : Means (StageIndex n)} {s : Program}
  {read : Channel x.H (Register Report)}

theorem mainRead_writer_apply (W : Writers (StageIndex n)) (I : Rails (StageIndex n))
    (hQ : Terminal A I W false read) (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J)
    (d : StageIndex n → ℕ) (v : D.rem.E) (B : Op (Register Report)) :
    read.pull B (J (D.V d v)) = ev (ket (writerRead W d)) B • J (D.V d v) := by
  obtain ⟨R, hR⟩ := QG.Scalar.Laboratory.labWorkingGauge_columns (D := D) hJ
  rw [hR]
  apply eqByTotal (QG.Scalar.Laboratory.labColumnTotal A.toColumns)
  rintro ⟨b,u⟩
  change ⟪A.V b u, read.pull B (A.V d (R v))⟫_ℂ =
    ⟪A.V b u, ev (ket (writerRead W d)) B • A.V d (R v)⟫_ℂ
  have h := hQ b d u (R v) B
  change ⟪A.V b u, read.pull B (A.V d (R v))⟫_ℂ =
    (if b = d then ⟪ket (writerRead W b), B (ket (writerRead W d))⟫_ℂ * ⟪u, R v⟫_ℂ else 0) at h
  rw [h, inner_smul_right]
  split_ifs with he
  · subst b
    rw [LinearIsometry.inner_map_map]
    rfl
  · rw [A.orthogonal _ _ he, mul_zero]

theorem mainRead_disabled
    (C : Canonical.Timing.Circle D S ε y (actions (StageLayout.wiring n) s n) (commands s S n))
    (hS : 0 < S) (hn : 4 ≤ n) (hDiv : 4 ∣ n)
    {t a : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {k : Use} (hk : k ≠ .entry) (ha : |a - terminal s S n k| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (hw : s.writer = false)
    (hQ : Terminal A ((StageLayout.wiring n).port s k) ((StageLayout.wiring n).memories s) false read)
    (i j : Lab.Letter) (b d : StageIndex n → ℕ) (hd : MainReadVacant s d)
    (u v : D.rem.E) (B : Op (Register Report)) :
    let T := mainReadPressed D s G S a J
    ⟪T i (D.V b u), read.pull B (T j (D.V d v))⟫_ℂ =
      ⟪ket i, ideal {s with accept := true} k B (ket j)⟫_ℂ * ⟪D.V b u, D.V d v⟫_ℂ := by
  let T := mainReadPressed D s G S a J
  let W := (StageLayout.wiring n).memories s
  let p := pressed (mainEntryInput s n) j d
  let q := ev (ket (some (none,none))) B
  have hCol : T j (D.V d v) = J (D.V p v) := by
    rw [mainReadPressed_apply, (gatePart_pressed_reads_disabled C hw hS hn hDiv ht hG hInit ha hd.1 v j).2]
  have hEigen : read.pull B (T j (D.V d v)) = q • T j (D.V d v) := by
    rw [hCol, mainRead_writer_apply W _ hQ hJ, (QG.Scalar.Laboratory.labRecordRead_ready (mainRead_entry_ready s j hd)).2]
  have hIdeal : ideal {s with accept := true} k B = q • 1 := by
    by_cases hr : reached s = true
    · rw [mainRead_ideal_of_reached s k hr, mainRead_idealWord_disabled s k hw hk]
    · apply mainRead_idealWord_scalar_held s k (Bool.eq_false_of_not_eq_true hr)
      rw [mainRead_idealWord_disabled s k hw hk, mainRead_scalar_entry,
        QG.Scalar.Records.ket_inner (0,0) (0,0), ite_eq_left rfl, mul_one]
  change ⟪T i (D.V b u), read.pull B (T j (D.V d v))⟫_ℂ = _
  rw [hEigen, inner_smul_right, trialOrthogonalWriter_inner T (mainReadPressed_orthogonal D s G S a J),
    hIdeal, mainRead_scalar_entry, mul_assoc]

private theorem mainRead_zeroWords (s : Program) {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (F : Lab.Letter → E) : (∑ r, wordCoefficient s (0,0) r • F r) = F (0,0) := by
  rw [Finset.sum_eq_single (0,0)]
  · simp [trialWordCoefficient_zero]
  · intro r _ hr
    simp [trialWordCoefficient_zero, hr]
  · simp

/-- The enabled classical reader measures the actual detector basis on
arrival. In the held case the same detector sees an empty entry and
therefore records the zero letter, also at the copied read. -/
theorem mainRead_classical
    (C : Canonical.Timing.Circle D S ε y (actions (StageLayout.wiring n) s n) (commands s S n))
    (hS : 0 < S) (hn : 4 ≤ n) (hDiv : 4 ∣ n)
    {t a : ℝ} (ht : |t - offer s S n| ≤ 0.01 * cell S n)
    {k : Use} (hk : k ≠ .entry) (ha : |a - terminal s S n k| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (t/S) u = u)
    (hJ : QG.Scalar.Laboratory.LabWorkingGauge A J) (hw : s.writer = true) (hc : s.coherent = false)
    (hQ : Terminal A ((StageLayout.wiring n).port s k) ((StageLayout.wiring n).memories s) false read)
    (i j : Lab.Letter) (b d : StageIndex n → ℕ) (hd : MainReadVacant s d)
    (u v : D.rem.E) (B : Op (Register Report)) :
    let T := mainReadPressed D s G S a J
    ⟪T i (D.V b u), read.pull B (T j (D.V d v))⟫_ℂ =
      ⟪ket i, ideal {s with accept := true} k B (ket j)⟫_ℂ * ⟪D.V b u, D.V d v⟫_ℂ := by
  let T := mainReadPressed D s G S a J
  let I := (StageLayout.wiring n).port s .entry
  let W := (StageLayout.wiring n).memories s
  let second := k == .second
  have hK : k = (if second then .second else .first) := by cases k <;> simp_all [second]
  have hDate : |a - terminal s S n (if second then .second else .first)| ≤ window S n := by rwa [← hK]
  have hI : live I := (StageLayout.joins s).2.1 .entry
  have hW : Function.Injective (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2) :=
    (StageLayout.joins s).2.2.1
  have hIW := (StageLayout.joins (n := n) s).2.2.2.1 .entry
  have hT : OrthogonalFamily ℂ (fun _ : Lab.Letter => x.H.E) T := mainReadPressed_orthogonal D s G S a J
  change ⟪T i (D.V b u), read.pull B (T j (D.V d v))⟫_ℂ = _
  by_cases hr : reached s = true
  · rw [mainRead_ideal_of_reached s k hr]
    refine trialRead_enabled_entries s k T hT read B (D.V b u) (D.V d v) hw hc hk ?_ i j
    intro l
    let output (r : Lab.Letter) := classicalTerminalOccupation W second l (pressed I r d)
    have hCol : labSupplyColumn T (D.V d v) (basisWord s l) =
        ∑ r, wordCoefficient s l r • J (D.V (output r) v) := by
      calc
        _ = J (G (a/S) (∑ r, wordCoefficient s l r •
            D.V (pressed ((StageLayout.wiring n).origin s) r d) v)) := by
          change labSupplyColumn T (D.V d v) (∑ r, wordCoefficient s l r • ket r) = _
          simp only [map_sum, map_smul]
          apply Finset.sum_congr rfl
          intro r _
          rw [labSupplyColumn_apply T (D.V d v) r, mainReadPressed_apply]
        _ = _ := by
          rw [gatePart_pressed_classical_basis C hw hc hr hS hn hDiv ht hG hInit second hDate hd.1 hd.2 v l,
            map_sum]
          simp only [map_smul, output, I, W]
    rw [hCol, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_smul, mainRead_writer_apply W _ hQ hJ,
      show writerRead W (output r) = recorded k l by
        rw [classicalTerminal_report W hW second l _ (mainRead_pressed_ready s I hIW r hd), ← hK],
      smul_comm]
  have hHeld : reached s = false := Bool.eq_false_of_not_eq_true hr
  let p := pressed (mainEntryInput s n) j d
  let out := classicalTerminalOccupation W second (0,0) p
  have hVac : ∀ r q, p (I r q) = 0 := by
    intro r q
    have hOff : I r q ∉ range (Function.uncurry (mainEntryInput s n)) := by
      simp only [mainEntryInput, hHeld, Bool.false_eq_true, ite_false]
      exact fun h => disjoint_left.mp (held_port_disjoint (s := s) (n/4) .entry) ⟨(r,q),rfl⟩ h
    change pressed (mainEntryInput s n) j d (I r q) = 0
    rw [QG.Scalar.Laboratory.labPressed_apply_off_rails _ j d hOff]
    exact hd.1.port s .entry r q
  have hReady := mainRead_entry_ready s j hd
  obtain ⟨V₁, V₂, hDet, hCopy, hDates⟩ := gatePart_pressed_reads_classical C hw hc hS hn hDiv ht hG hInit
  have hCol : T j (D.V d v) = J (D.V out v) := by
    rw [mainReadPressed_apply, (hDates second a hDate d hd.1 v j).2]
    have hExpansion := ordinaryTerminal_basis D I hI W hIW s V₁ V₂ hDet second (fun _ => hCopy)
      p ⟨hVac,hReady⟩ (0,0) v
    have hMap : ordinaryWordMap D I hI s (0,0) (D.V p v) = D.V p v := by
      simp only [ordinaryWordMap, sum_apply, smul_apply, LinearIsometry.coe_toContinuousLinearMap]
      rw [mainRead_zeroWords s, QG.Scalar.Laboratory.labPressedWriter_apply, trialPressed_zero I hI p hVac]
    rw [hMap, mainRead_zeroWords s, trialPressed_zero I hI p hVac] at hExpansion
    exact congrArg J hExpansion
  let q := ev (ket (recorded k (0,0))) B
  have hEigen : read.pull B (T j (D.V d v)) = q • T j (D.V d v) := by
    rw [hCol, mainRead_writer_apply W _ hQ hJ,
      show writerRead W out = recorded k (0,0) by
        rw [classicalTerminal_report W hW second (0,0) p hReady, ← hK]]
  have hIdeal : ideal {s with accept := true} k B = q • 1 := by
    apply mainRead_idealWord_scalar_held s k hHeld
    have hBasis : basisWord s (0,0) = ket (0,0) := mainRead_zeroWords s ket
    rw [← hBasis, trialRead_idealWord_basis s k hw hc hk, hBasis, inner_smul_right,
      QG.Scalar.Records.ket_inner (0,0) (0,0), ite_eq_left rfl, mul_one]
  rw [hEigen, inner_smul_right, trialOrthogonalWriter_inner T hT, hIdeal, mainRead_scalar_entry, mul_assoc]

end QG.Scalar.Measurements.Laboratory
