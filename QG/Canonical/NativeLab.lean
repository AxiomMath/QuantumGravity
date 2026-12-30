import QG.Canonical.LaboratoryAccess
import QG.Canonical.ChargeCeilings
import QG.Witness.Amplification

/-! Laboratory conditions for Theorem 16(iii). Compare the installed laboratory at fixed
supply, opening, inputs and terminal setting through both count limits. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical Topology

namespace QG.Canonical.NativeLab

open QG.ScalarModel QG.ScalarModel.Lab QG.Recognition QG.Witness
open LabAdmission (ReachedTrigger triggerRequest)
open ChargeCeilings (Kind)

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
variable {A : OscFrame w ι}

/-- Keep the actual joint opening channel and let only the field wait change. -/
def pretrigger (o : Opening A) (U : Unitary x.H x.H) : Channel (Register Lab.Letter) x.H where
  toOperation := feed o.supply.output (feed o.split.left (rotation U).toOperation)
  total := by
    change o.supply.output.pull (o.split.left.pull ((rotation U).pull 1)) = 1
    rw [(rotation U).total, o.split.left.total, o.supply.output.total]

omit [Fintype ι] in
theorem pretriggerPull (o : Opening A) (U : Unitary x.H x.H) (B : Op x.H) :
    (pretrigger o U).pull B = o.supply.output.pull (o.split.left.pull (pullOp U B)) := by
  change o.supply.output.pull (o.split.left.pull ((rotation U).pull B)) = _
  rw [rotationPull]

omit [Fintype ι] in
theorem pretriggerActual (o : Opening A) (dt : ℝ) (B : Op x.H) :
    (pretrigger o (x.wait (dt*c.length))).pull B = o.localOutput dt B :=
  pretriggerPull o _ B

variable {T : Installation w ι} {s : Program} {ρ : State x.H}

def terminalRead (o : Opening A) (U : Unitary x.H x.H)
    (J : Instrument x.H x.H Admission.Record Stamp) (history : Admission.Record)
    {R : Type} [Countable R] (input : Density (Idle (Register Lab.Letter) R)) {m : ℕ}
    (D : Fin m → Set Stamp) (B : Fin m → Op (joint x.H R)) : ℂ :=
  ∑ j, input.read ((extendOp R (feed (pretrigger o U) (J.event history (D j)))).pull (B j))

/-- Test disjoint bounded joint readings on the stamp events before dividing
by any event probability, including the event of all stamps. -/
def TerminalLimit (o : Opening A) (dt : ℝ) (input : State (Register Lab.Letter))
    (family : Native.Family x (triggerRequest T s ρ)) : Prop :=
  let req := triggerRequest T s ρ
  ∀ ε > (0 : ℝ), Native.EventuallyBoth fun i =>
    ∀ (R : Type) [Countable R] (v : Density (Idle (Register Lab.Letter) R)),
      HasMarginal v input →
      ∀ (m : ℕ) (D : Fin m → Set Stamp), (∀ j, MeasurableSet (D j)) →
        Pairwise (fun j k => Disjoint (D j) (D k)) →
        ∀ (B : Fin m → Op (joint x.H R)), (∀ j, ‖B j‖ ≤ 1) →
          ‖terminalRead o (i.wait (dt*c.length)) (family i) req.history v D B -
            terminalRead o (x.wait (dt*c.length)) req.proposed req.history v D B‖ < ε

/-- The capped physical energy-momentum readings use the same physical
charge on both runs. The native time generator is read in its own oscillator
coordinates. Both measurements occur before the terminal trigger. -/
def ChargeAt (o : Opening A) (dt ceiling ε : ℝ) (i : Native.Index x)
    (input : State (Register Lab.Letter)) (ρ : State x.H) : Prop :=
  let advance := pretrigger o (i.wait (dt*c.length))
  let energy := fun e : ℝ => (Kind.cap .positive ceiling e : ℂ)
  let nativeEnergy := isometry (x.Q.embed i.site).symm.toLinearIsometry (i.energy.bounded energy)
  |(input.read (advance.pull nativeEnergy)).re - (ρ.read (x.D.energy.bounded energy)).re| < ε ∧
  ∀ j : Fin 4,
    let coordinate : Four → ℝ := Fin.cases Prod.fst (fun k p => p.2 k) j
    let B := x.C.charge.bounded (fun p => (Kind.cap .signed ceiling (coordinate p) : ℂ))
    |(input.read (advance.pull B)).re - (ρ.read B).re| < ε

/-- Both trials use the same ceiling and pair of count floors. The letter and
vacant input have already been fixed at this opening. -/
def ChargeLimit (o : Opening A) (dt : ℝ) (input : State (Register Lab.Letter))
    (ρ blank : State x.H) : Prop :=
  ∀ ceiling > (0 : ℝ), ∀ ε > (0 : ℝ), Native.EventuallyBoth fun i =>
    ChargeAt o dt ceiling ε i input ρ ∧ ChargeAt o dt ceiling ε i (stateAt (0, 0)) blank

/-- The opening, supply, terminal stock and vacant passage are fixed before
removing the counts. The trigger for that reached stock is the one selected
by the rule, at the installed setting and history. -/
def TriggerAdmissions (T : Installation w ι) (j n : ℕ) (δ : ℝ)
    (rule : Admission.Rule x) : Prop :=
  ∀ s t, |t - offer s (physicalS j) n| ≤ 0.01 * cell (physicalS j) n →
    ∀ input ∈ allowed, ∃ ρ ν σ, ReachedTrigger T s j n δ t input ρ ν σ ∧
      let o := T.openAt s t
      let dt := terminal s (physicalS j) n .second - t
      (∀ blank : State x.H, Timing.PassageCharge o.supply o.split dt (stateAt (0, 0)) blank →
        ChargeLimit o dt input ρ blank) ∧
      rule.operate (.trigger j s) (triggerRequest T s ρ) (TerminalLimit o dt input)

theorem TriggerAdmissions.admission {j n : ℕ} {δ : ℝ} {rule : Admission.Rule x}
    (h : TriggerAdmissions T j n δ rule) : LabAdmission.TriggerAdmissions T j n δ rule.trigger := by
  intro s t ht input hi
  obtain ⟨ρ, ν, σ, hstock, _, hg⟩ := h s t ht input hi
  exact ⟨ρ, ν, σ, hstock, hg.1⟩

/-- The single laboratory diagonal from the installed admission statement,
with count removal at each reached terminal use on that diagonal. -/
def Laboratory (w : Field x) (rule : Admission.Rule x) : Prop :=
  ∃ (patterns : CellPatterns.Library) (n q m : ℕ → ℕ) (R : Smoothing) (δ : ℕ → ℝ) (C : ℝ)
    (T : ∀ j, Installation w (Fin (m j)))
    (shots : ℕ → Timing.Check → Bool → ℝ → Timing.TrialShot x),
    Tendsto n atTop atTop ∧ Tendsto q atTop atTop ∧
    subpower atTop physicalS (fun j => (n j : ℝ)) 0 ∧
    0 < C ∧ Tendsto δ atTop (𝓝[>] 0) ∧
    (∀ᶠ j in atTop, 4 ∣ n j ∧ Timing.Delivery patterns (T j) j (n j) (q j) C (δ j) (shots j) ∧
      TriggerAdmissions (T j) j (n j) (δ j) rule ∧
      LaboratoryAccess.Grants (T j) j (n j) (δ j) rule) ∧
    ∀ outer > (0 : ℝ), ∀ A > (0 : ℝ), ∀ η : ℕ → ℝ, Tendsto η atTop (𝓝[>] 0) →
      ∃ B > A, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝[>] 0) ∧
        ∀ᶠ j in atTop, η j ≤ ε j ∧ Lab.comparison (T j) R j (n j) A outer B (η j) (ε j) ∧
          Timing.trialGeometry x (shots j) R j (n j) A outer B (η j) (ε j)

theorem Laboratory.admission {rule : Admission.Rule x} (h : Laboratory w rule) :
    LabAdmission.LaboratoryWithAdmission w rule.trigger := by
  obtain ⟨patterns, n, q, m, R, δ, C, T, shots, hn, hq, sub, hC, hδ, lab, geometry⟩ := h
  exact ⟨patterns, n, q, m, R, δ, C, T, shots, hn, hq, sub, hC, hδ,
    lab.mono (fun _ h => ⟨h.1, h.2.1, h.2.2.1.admission⟩), geometry⟩

end QG.Canonical.NativeLab
