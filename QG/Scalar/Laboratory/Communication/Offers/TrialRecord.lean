import QG.Scalar.Laboratory.Communication.Offers.TrialMemory
import QG.Scalar.Laboratory.Controls.LabTerminalCopy

/-! Ordinary loadRecord and native copy on both direct record layers. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing
open private labRecordAt_ready labWriter_address_ne from QG.Scalar.Laboratory.Controls.LabTerminalCopy

variable {c : Constants} {x : Realized c} {w : Field x} {n : ℕ}
  {A : OscFrame w (StageIndex n)} {D : Ordinary A}
  {S ε : ℝ} {y : Means (StageIndex n)} {z : Check}

private def trialCopied (M : Writers (StageIndex n)) (a : StageIndex n → ℕ) : StageIndex n → ℕ :=
  propagate (M false true) (M true true) (propagate (M false false) (M true false) a)

private theorem trialCopy_action (M : Writers (StageIndex n)) (V : Unitary x.H x.H)
    (hV : Canonical.Timing.does D V (.copy M)) (b : StageIndex n → ℕ) (v : D.rem.E) :
    V (D.V b v) = D.V (trialCopied M b) v := hV b v

/-- Exact ordinary occupancy produced by the original record offer and,
only for a first record at the enabled second read, by its copy. -/
def trialRecordOccupation (z : Check) (last : Bool) (k : Use) (f : Lab.Flag)
    (b : StageIndex n → ℕ) : StageIndex n → ℕ :=
  let M := (StageLayout.wiring n).memories z.site
  let d := loadRecord M last f b
  if trialSecondAction last z k then trialCopied M d else d

/-- The occupation column has the same report as the corresponding
diagonal coefficient of `fromRecord`, including the ready flag. -/
theorem trialRecordOccupation_report (last : Bool) (k : Use) (f : Lab.Flag)
    {b : StageIndex n → ℕ} (hb : TrialRecordsVacant z b) :
    readPair ((StageLayout.wiring n).memories z.site) (trialRecordOccupation z last k f b) =
      some (if last then (none,f) else (f,if z.second && k == .second then f else none)) := by
  let M := (StageLayout.wiring n).memories z.site
  have hM : Function.Injective (fun p : Bool × Bool × Fin 4 => M p.1 p.2.1 p.2.2) :=
    (StageLayout.joins z.site).2.2.1
  have hRow (k : Bool) : Function.Injective (Function.uncurry (M k)) := by
    intro i j hij
    exact congrArg Prod.snd (hM (a₁ := (k,i)) (a₂ := (k,j)) hij)
  have hOther (p : Bool) (hp : p ≠ last) (j : Bool) :
      ready (M p j) (loadRecord M last f b) := by
    intro i
    rw [QG.Scalar.Laboratory.labLoadRecord_off M last f b (fun ⟨⟨j',i'⟩, h⟩ =>
      labWriter_address_ne M hM (.inl hp) i i' h.symm)]
    exact hb p j i
  have hLoaded := QG.Scalar.Laboratory.labRecordAt_loadRecord_of_ready M last (hRow last) f b (hb last)
  by_cases hOn : trialSecondAction last z k
  · obtain ⟨hl, hs, rfl⟩ := hOn
    subst last
    have hReady := hOther true (by decide)
    simp only [trialRecordOccupation, trialSecondAction, hs, and_self, ite_true, Bool.false_eq_true,
      ite_false, beq_self_eq_true, Bool.and_self]
    cases f with
    | none =>
      have hFirst (j : Bool) : ready (M false j) (loadRecord M false none b) := by
        intro i
        rw [QG.Scalar.Laboratory.labLoadRecord_apply M false (hRow false), hb false j i]
        rfl
      rw [trialCopied, QG.Scalar.Laboratory.labRecordCopy_ready M hFirst]
      exact (QG.Scalar.Laboratory.labRecordRead_ready (W := M) (fun p => by cases p; exact hFirst; exact hReady)).1
    | some l =>
      have hFirst : writerValue M (loadRecord M false (some l) b) false l := by
        intro j i
        rw [QG.Scalar.Laboratory.labLoadRecord_apply M false (hRow false), hb false j i]
        simp [recordDigit]
      exact (QG.Scalar.Laboratory.labRecordCopy_second M hM hFirst hReady).1
  · simp only [trialRecordOccupation, ite_eq_right hOn]
    cases last
    · have hNo : (z.second && k == .second) = false := by
        apply Bool.eq_false_of_not_eq_true
        intro h
        have hs : z.second = true := by cases hj : z.second <;> simp_all
        have hk : k = .second := by cases k <;> simp_all
        exact hOn ⟨rfl, hs, hk⟩
      simp only [Bool.false_eq_true, ite_false, hNo]
      unfold readPair
      rw [show recordAt M false (loadRecord M false f b) = some f from hLoaded,
        labRecordAt_ready (hOther true (by decide))]
      rfl
    · simp only [ite_true]
      unfold readPair
      rw [labRecordAt_ready (hOther false (by decide)),
        show recordAt M true (loadRecord M true f b) = some f from hLoaded]
      rfl

/-- The direct record offer and both of its allowed reads preserve the
bare ready column. The accepted vector follows precisely the raw
loadRecord/copy occupation used by the original report channel. -/
theorem gatePart_trial_record_basis (last : Bool) (hz : z.port = .record last) (hLocal : z.local)
    (C : TrialColumnCircle D S ε y z) (hS : 0 < S) (hn : 4 ≤ n)
    {t a : ℝ} (ht : |t - z.whenOffered S n true| ≤ 0.01 * cell S n)
    {k : Use} (hk : k = trialLayer last ∨ k = .second)
    (ha : |a - z.whenRead S n k| ≤ window S n)
    {G : ℝ → Unitary x.H x.H} (hG : GateDerivative C G) (hInit : ∀ u, G (-1) u = u)
    {b : StageIndex n → ℕ} (hb : TrialRecordsVacant z b) (v : D.rem.E) (f : Lab.Flag) :
    let M := (StageLayout.wiring n).memories z.site
    G (t/S) (D.V b v) = D.V b v ∧ trialColumnAt G S t a (D.V b v) = D.V b v ∧
      trialColumnAt G S t a (D.V (loadRecord M last f b) v) = D.V (trialRecordOccupation z last k f b) v ∧
      readPair M (trialRecordOccupation z last k f b) =
        some (if last then (none,f) else (f,if z.second && k == .second then f else none)) := by
  dsimp only
  have hAlt : z.alternative true := by simp [Check.alternative, hz]
  have hClassical : z.site.coherent = false := by simpa [hz] using hLocal.2
  have hKind : z.port = .record last ∨ z.port = .memory last := Or.inl hz
  have hOpen (u : x.H.E) : G (t/S) u = u :=
    (gatePart_trial_record_memory_opening C hKind hAlt hS hn ht hG u).trans (hInit u)
  obtain ⟨V, hV, hDates⟩ := gatePart_trial_record_memory_reads C hKind hAlt hS hn ht hG
  have hEq (u : x.H.E) : trialColumnAt G S t a u =
      if last = false ∧ z.second = true ∧ k = .second then V u else u := by
    rw [trialColumnAt, hDates k hk a ha, (G _).apply_symm_apply]
  refine ⟨hOpen _, ?_, ?_, trialRecordOccupation_report last k f hb⟩
  · by_cases hOn : last = false ∧ z.second = true ∧ k = .second
    · have hCopy : Canonical.Timing.does D V (.copy ((StageLayout.wiring n).memories z.site)) := by
        simpa [mainWriteStep, hClassical] using hV hOn.1 hOn.2.1
      rw [hEq, ite_eq_left hOn]
      exact trialCopy_ready V _ hCopy b (hb false) v
    · rw [hEq, ite_eq_right hOn]
  · rw [hEq, trialRecordOccupation]
    by_cases hOn : last = false ∧ z.second = true ∧ k = .second
    · have hCopy : Canonical.Timing.does D V (.copy ((StageLayout.wiring n).memories z.site)) := by
        simpa [mainWriteStep, hClassical] using hV hOn.1 hOn.2.1
      rw [ite_eq_left hOn, ite_eq_left (show trialSecondAction last z k from hOn)]
      exact trialCopy_action _ V hCopy _ v
    · rw [ite_eq_right hOn, ite_eq_right (show ¬ trialSecondAction last z k from hOn)]

end QG.Scalar.Measurements.Laboratory
