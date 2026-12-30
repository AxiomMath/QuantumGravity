import QG.Canonical.Supplied

/-! Admission at each guarded supply and each terminal use of the same installed
laboratory. -/

noncomputable section

namespace QG.Canonical.LaboratoryAccess
open ScalarModel ScalarModel.Lab

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

/-- Bill the unconditional load, including its returned flag and the entire
outgoing field, using the vacant input to the same opening as reference. -/
def OfferGrant (T : Installation w ι) (j : ℕ) (δ : ℝ) (rule : Admission.Rule x)
    (s : Program) (t : ℝ) (input : State (Register Lab.Letter)) : Prop :=
  let o := T.openAt s t
  ∃ actual blank : State x.H,
    Timing.PassageCharge o.supply o.split 0 input actual ∧
    Timing.PassageCharge o.supply o.split 0 (stateAt (0, 0)) blank ∧
    let debit := Timing.fourMean x actual - Timing.fourMean x o.supply.stock
    let work := (Timing.fourMean x actual - Timing.fourMean x blank).1
    Timing.passageDebit o.supply o.split (0, 0) input 0 debit work j δ ∧
    rule.external (.offer j s t) o.supply.stock input o.supply.output.pull
      (max (stateMean o.supply.stock x.D.energy) (stateMean actual x.D.energy)) work

/-- The body of the terminal test at a specified decoder. -/
def TerminalChecks (T : Installation w ι) (s : Program) (S : ℝ) (n : ℕ)
    (k : Use) (t a δ : ℝ) (D : Channel x.H (Register Report)) : Prop :=
  let o := T.openAt s t
  let M := supportedLabels x (Metric.ball (c.length • readPoint s S) (cell S n * c.length))
  Terminal T.modes (T.rails s k) (T.write s) ((s.coherent && s.writer) || k == .entry) D ∧
    Accessible M D.pull ∧ o.flags s k D (a-t) δ ∧
    ErrorLE (o.actual D (a-t)) (ideal s k) δ allowed ∧
    (s.trial = .long → s.writer → s.accept → k ≠ .entry →
      if reached s then contactRead s (o.actual D (a-t)) δ
      else RestrictedPrivacy (o.localOutput (a-t)) M δ allowed)

def TerminalGrant (T : Installation w ι) (j n : ℕ) (δ : ℝ) (rule : Admission.Rule x)
    (s : Program) (k : Use) (t a : ℝ) : Prop :=
  ∃ D, TerminalChecks T s (physicalS j) n k t a δ D ∧
    ∀ input ∈ allowed,
      (∃ ρ, Reduced ((T.openAt s t).localOutput (a-t)) input ρ) ∧
      ∀ ρ : State x.H, Reduced ((T.openAt s t).localOutput (a-t)) input ρ →
        rule.call (.terminal j s k t a) ρ D.pull (stateMean ρ x.D.energy) 0

def Grants (T : Installation w ι) (j n : ℕ) (δ : ℝ) (rule : Admission.Rule x) : Prop :=
  let S := physicalS j
  ∀ s t, |t - offer s S n| ≤ 0.01 * cell S n →
    Reduced (waitMap x ((t + S) * c.length)) (T.install s) (T.openAt s t).supply.stock ∧
    (∀ input ∈ allowed, OfferGrant T j δ rule s t input) ∧
    ∀ k a, |a - terminal s S n k| ≤ window S n / 2 → TerminalGrant T j n δ rule s k t a

end QG.Canonical.LaboratoryAccess
