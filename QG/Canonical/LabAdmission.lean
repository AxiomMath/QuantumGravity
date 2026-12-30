import QG.Canonical.Timing
import QG.Witness.Global

/-! Admission for the terminal laboratory trigger on the stock reached through the actual
opening, with the full outcome space in the output. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal Topology
namespace QG.Canonical.LabAdmission
open ScalarModel ScalarModel.Lab

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

/-- The terminal trigger is an instantaneous read of the reached stock.
Its request has no drives. The opening's signed work is recorded in
`ReachedTrigger` as part of the passage bill. -/
def triggerRequest (T : Installation w ι) (s : Program) (ρ : State x.H) : Request x.H where
  port := x.H
  outcome := Stamp
  background := 0
  stock := ρ
  history := 0
  clock := x.D.energy
  controls := []
  peak := stateMean ρ x.D.energy
  work := 0
  proposed := T.triggers s

/-- The same terminal stock carries the stamp law and the physical price.
The passage compares it with the vacant input at the same opening and date.
The output state uses the event of all stamps. -/
structure ReachedTrigger (T : Installation w ι) (s : Program) (j n : ℕ) (δ t : ℝ)
    (input : State (Register Lab.Letter)) (ρ : State x.H) (ν : Measure Stamp)
    (σ : State x.H) : Prop where
  openingStock : Reduced (waitMap x ((t+physicalS j)*c.length)) (T.install s) (T.openAt s t).supply.stock
  terminalStock : Reduced ((T.openAt s t).localOutput (terminal s (physicalS j) n .second - t))
    input ρ
  prints : Prints (T.triggers s) 0 ρ ν
  onTime : ν.real {r | Timing.onTime s (physicalS j) n δ
    (List.ofFn fun i : Fin r.1 => r.2 i)} ≥ 1 - δ
  effects : ∀ D, MeasurableSet D → ((T.triggers s).event 0 D).pull 1 ∈ T.clock s
  passage :
    let o := T.openAt s t
    let dt := terminal s (physicalS j) n .second - t
    Timing.FiniteCharge x o.supply.stock ∧ ∃ (blank : State x.H) (debit : Four) (work : ℝ),
      Timing.PassageCharge o.supply o.split dt input ρ ∧
      Timing.PassageCharge o.supply o.split dt (stateAt (0, 0)) blank ∧
      debit = Timing.fourMean x ρ - Timing.fourMean x o.supply.stock ∧
      work = (Timing.fourMean x ρ - Timing.fourMean x blank).1 ∧ |work| ≤ δ * c.mass ∧
      Prices x j δ blank ρ ∧ Prices x j δ blank blank
  fullOutput : Reduced ((T.triggers s).event 0 Set.univ).pull ρ σ

variable {T : Installation w ι} {s : Program} {j n q : ℕ} {C δ t : ℝ}
  {input : State (Register Lab.Letter)} {ρ σ : State x.H} {ν : Measure Stamp}
  {patterns : CellPatterns.Library}
  {shots : Timing.Check → Bool → ℝ → Timing.TrialShot x}

private theorem terminal_in_Icc
    (ht : |t - offer s (physicalS j) n| ≤ 0.01 * cell (physicalS j) n) :
    terminal s (physicalS j) n .second ∈
      Set.Icc t (terminal s (physicalS j) n .second + window (physicalS j) n) := by
  have hS : 0 ≤ physicalS j := by unfold physicalS; positivity
  have hlink : 0 ≤ link (physicalS j) n := div_nonneg hS (Nat.cast_nonneg _)
  have hcell : 0 ≤ cell (physicalS j) n := div_nonneg hlink (by norm_num)
  have hwindow : 0 ≤ window (physicalS j) n := div_nonneg hcell (by norm_num)
  have hguard : 0 ≤ Lab.guard s (physicalS j) := by
    unfold Lab.guard
    split
    · exact le_rfl
    · split
      · exact div_nonneg hS (by norm_num)
      · exact mul_nonneg (by norm_num) hS
  have hoffer : offer s (physicalS j) n ≤ Lab.guard s (physicalS j) := by
    cases hs : s.trial with
    | sender | long => simpa only [offer, hs] using hguard
    | receiver => simp only [offer, hs, le_refl]
    | writer =>
      simp only [offer, hs]
      linarith
  refine ⟨?_, le_add_of_nonneg_right hwindow⟩
  have hdate := (abs_le.mp ht).2
  unfold terminal
  change t ≤ Lab.guard s (physicalS j) + 8 * cell (physicalS j) n
  linarith

private theorem prices_of_sameState {actual blank : State x.H} (same : SameState ρ actual)
    (price : Prices x j δ blank actual) : Prices x j δ blank ρ := by
  have hmean : ρ.mean x.D.energy = actual.mean x.D.energy := by
    rw [Witness.trueMean ρ, Witness.trueMean actual, Witness.sameLaw _ same]
  obtain ⟨charge, diff, ⟨bound, nonneg⟩, tail⟩ := price
  refine ⟨?_, ?_, ⟨?_, nonneg⟩, ?_⟩
  · unfold chargeError at *
    rw [Witness.trueCharges, Witness.sameLaw _ same, ← Witness.trueCharges]
    exact charge
  · simpa only [stateMean, hmean] using diff
  · rw [hmean]
    exact bound
  · unfold probability at tail ⊢
    rw [same]
    exact tail

/-- Select the terminal stock from the print witness, then identify its
charge law with the actual side of the signed passage bill. -/
theorem reachedTrigger (h : Timing.Delivery patterns T j n q C δ shots)
    (ht : |t - offer s (physicalS j) n| ≤ 0.01 * cell (physicalS j) n)
    (hinput : input ∈ allowed) : ∃ ρ ν σ, ReachedTrigger T s j n δ t input ρ ν σ := by
  obtain ⟨debits, _, _, reads, _⟩ := h.2.2.2 s t ht
  obtain ⟨ρ, ν, hterminal, prints, punctual, effects⟩ := reads input hinput
  obtain ⟨opening, _, _, _, _, _, bills⟩ := debits
  obtain ⟨debit, work, supplyFinite, actual, blank, actualPassage, blankPassage, hdebit,
      hwork, workBound, actualPrice, blankPrice⟩ :=
    bills input hinput _ (terminal_in_Icc ht)
  have actualReduced :
      Reduced ((T.openAt s t).localOutput (terminal s (physicalS j) n .second - t))
        input actual := by
    simpa only [Opening.localOutput, mul_comm c.length] using actualPassage.fieldReduced
  have same : SameState ρ actual := fun B => (hterminal B).trans (actualReduced B).symm
  have sameLaw : Timing.physicalLaw x ρ = Timing.physicalLaw x actual :=
    Witness.sameLaw x.C.charge same
  have sameMean : Timing.fourMean x ρ = Timing.fourMean x actual := by
    unfold Timing.fourMean
    rw [sameLaw]
  let P : Channel x.H x.H :=
    ⟨(T.triggers s).event 0 Set.univ, (T.triggers s).total 0⟩
  obtain ⟨σ, output⟩ := Witness.channelState P ρ
  refine ⟨ρ, ν, σ, opening, hterminal, prints, punctual, effects, ?_, fun B => (output B).symm⟩
  refine ⟨supplyFinite, blank, debit, work, ?_, blankPassage, ?_, ?_, workBound,
    prices_of_sameState same actualPrice, blankPrice⟩
  · obtain ⟨joint, pull, flags, jointReduced, fieldReduced, finite, law⟩ := actualPassage
    refine ⟨joint, pull, flags, jointReduced, fun B => (same B).trans (fieldReduced B), ?_, ?_⟩
    · simpa only [Timing.FiniteCharge, sameLaw] using finite
    · simpa only [sameLaw] using law
  · simpa only [sameMean] using hdebit
  · simpa only [sameMean] using hwork

theorem ReachedTrigger.meanBound (h : ReachedTrigger T s j n δ t input ρ ν σ) :
    MeanBound ρ x.D.energy (c.mass * (physicalS j) ^ (0.05 : ℝ)) := by
  obtain ⟨_, blank, _, _, _, _, _, _, _, price, _⟩ := h.passage
  exact price.2.2.1

/-- The peak quote is evaluated in the finite first-moment domain of the
actual incoming four-charge law and the actual time generator. -/
theorem ReachedTrigger.inputCharge (h : ReachedTrigger T s j n δ t input ρ ν σ) :
    Timing.FiniteCharge x (triggerRequest T s ρ).stock ∧
      (triggerRequest T s ρ).stock.mean x.D.energy ≠ ⊤ := by
  obtain ⟨_, _, _, _, passage, _⟩ := h.passage
  obtain ⟨_, _, _, _, _, finite, _⟩ := passage
  exact ⟨finite, ne_of_lt (h.meanBound.1.trans_lt ENNReal.ofReal_lt_top)⟩

theorem triggerRequest_peak_nonneg :
    0 ≤ (triggerRequest T s ρ).peak := ENNReal.toReal_nonneg

abbrev TriggerGrant (x : Realized c) := ℕ → Program → Request x.H → Prop

/-- Each guarded offer and allowed input has a reached trigger whose
terminal request satisfies the grant rule. -/
def TriggerAdmissions (T : Installation w ι) (j n : ℕ) (δ : ℝ)
    (grant : TriggerGrant x) : Prop :=
  ∀ s t, |t - offer s (physicalS j) n| ≤ 0.01 * cell (physicalS j) n →
    ∀ input ∈ allowed, ∃ ρ ν σ, ReachedTrigger T s j n δ t input ρ ν σ ∧
      grant j s (triggerRequest T s ρ)

/-- The operation selected at the reached stock is the very trigger
used by the print law and full output at this opening. -/
theorem TriggerAdmissions.selected {grant : TriggerGrant x}
    (h : TriggerAdmissions T j n δ grant) (realized : ∀ j s r, grant j s r → Installed x r)
    (ht : |t - offer s (physicalS j) n| ≤ 0.01 * cell (physicalS j) n)
    (hinput : input ∈ allowed) :
    ∃ ρ ν σ, ReachedTrigger T s j n δ t input ρ ν σ ∧
      x.Q.operation (triggerRequest T s ρ) = some (T.triggers s) := by
  obtain ⟨ρ, ν, σ, reached, granted⟩ := h s t ht input hinput
  exact ⟨ρ, ν, σ, reached, realized j s _ granted⟩

/-- The diagonal's reached terminal requests satisfy the grant rule
on the same dates and designs. -/
def LaboratoryWithAdmission (w : Field x) (grant : TriggerGrant x) : Prop :=
  ∃ (patterns : CellPatterns.Library) (n q m : ℕ → ℕ) (R : Smoothing) (δ : ℕ → ℝ) (C : ℝ)
    (T : ∀ j, Installation w (Fin (m j)))
    (shots : ℕ → Timing.Check → Bool → ℝ → Timing.TrialShot x),
    Tendsto n atTop atTop ∧ Tendsto q atTop atTop ∧
    subpower atTop physicalS (fun j => (n j : ℝ)) 0 ∧
    0 < C ∧ Tendsto δ atTop (𝓝[>] 0) ∧
    (∀ᶠ j in atTop, 4 ∣ n j ∧ Timing.Delivery patterns (T j) j (n j) (q j) C (δ j) (shots j) ∧
      TriggerAdmissions (T j) j (n j) (δ j) grant) ∧
    ∀ outer > (0 : ℝ), ∀ A > (0 : ℝ), ∀ η : ℕ → ℝ, Tendsto η atTop (𝓝[>] 0) →
      ∃ B > A, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝[>] 0) ∧
        ∀ᶠ j in atTop, η j ≤ ε j ∧ Lab.comparison (T j) R j (n j) A outer B (η j) (ε j) ∧
          Timing.trialGeometry x (shots j) R j (n j) A outer B (η j) (ε j)

theorem LaboratoryWithAdmission.laboratory {grant : TriggerGrant x}
    (h : LaboratoryWithAdmission w grant) : Laboratory w := by
  obtain ⟨patterns, n, q, m, R, δ, C, T, shots, hn, hq, sub, hC, hδ, lab, geometry⟩ := h
  exact ⟨patterns, n, q, m, R, δ, C, T, shots, hn, hq, sub, hC, hδ,
    lab.mono (fun _ hj => ⟨hj.1, hj.2.1⟩), geometry⟩

end QG.Canonical.LabAdmission
