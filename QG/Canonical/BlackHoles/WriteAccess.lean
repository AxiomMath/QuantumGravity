import QG.Canonical.Supplied
import QG.Canonical.BlackHoles.Capture
import QG.Canonical.BlackHoles.LogicalStock

/-! The coherent load, independent write and reached recovery use the common rule. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ENNReal

namespace QG.Canonical.WriteAccess

open ScalarModel ScalarModel.Null ScalarModel.BH

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : BH.System w f J F}
  {i : Bool} {R κ : ℝ} {L : BH.Strip B} {P : BH.Columns L i R κ}

/-- The returned source has a fixed empty row on the whole logical input,
while the field leg is the coherent entrance used by capture. -/
structure LoadOutput (P : BH.Columns L i R κ) where
  H : Hilbert
  split : Split x.H Letters H
  load : Iso Letters H
  coherent : ∀ v, load v = split.pair (P.enter v) (ket 0)

/-- The field starts in vacuum. The load charges the entered mean field
energy and uses the same supplied isometry for every logical density. -/
def loadGranted (rule : Admission.Rule x) (growing : Bool) (P : BH.Columns L i R κ) : Prop :=
  ∃ W : LoadOutput P, ∀ ρ : State Letters,
    let stock := LogicalStock.enter P.enter ρ
    let energy := stateMean stock x.D.energy
    stock.mean x.D.energy < ⊤ ∧
      rule.external (.load i growing R κ) (Admission.ground x) ρ (isometry W.load) energy energy

variable (W : BH.FreshWrite P)

/-- The pre- and post-exchange energies refer to the full input. The
registered channel retains the exchanged qubit and bills the signed field
energy change. -/
def replaceGranted (rule : Admission.Rule x) (δ : ℝ) : Prop :=
  ∀ ρ : State W.input, ∃ before after : State x.H,
    Reduced W.before ρ before ∧ Reduced W.after ρ after ∧
    before.mean x.D.energy < ⊤ ∧ after.mean x.D.energy < ⊤ ∧
    let e₀ := stateMean before x.D.energy
    let e₁ := stateMean after x.D.energy
    |e₀ - e₁| ≤ δ * c.mass ∧
    rule.external (.replace i R κ) before ρ (isometry W.zero ∘ pullOp W.swap)
      (max e₀ e₁) (e₁ - e₀)

theorem replaceGranted.energyChange {rule : Admission.Rule x} {δ : ℝ}
    (h : replaceGranted W rule δ) : energyChange x W.before W.after δ := by
  intro ρ
  obtain ⟨before, after, hb, ha, hfb, hfa, hprice, _⟩ := h ρ
  exact ⟨before, after, hb, ha, hfb, hfa, hprice⟩

variable {W} {b : Radius} {t : ℝ} (D : BH.InternalRead W b t)

/-- The decoder reads the actual equipment after the last-unit drive. -/
def recoveryPull : Pull x.H Qubit :=
  D.fresh ∘ pullOp (D.U c.length) ∘ D.apparatus.split.right.pull ∘ D.decoder.pull

/-- The field request carries the compression through the specified
fresh equipment of the actual physical control. -/
def recoveryControl (s : ℝ) : Op x.H :=
  D.fresh ((c.mass * D.shape (s / c.length)) • D.control)

/-- The total mean along the drive uses both actual marginals, including
charges on the fresh equipment. -/
def recoveryMean (ρ : State W.input) (u e : ℝ) : Prop :=
  ∃ field : State x.H, ∃ equipment : State D.apparatus.equipment,
    Reduced (D.on u ∘ D.apparatus.split.left.pull) ρ field ∧
    Reduced (D.on u ∘ D.apparatus.split.right.pull) ρ equipment ∧
    field.mean x.D.energy < ⊤ ∧ equipment.mean D.apparatus.A < ⊤ ∧
    e = stateMean field x.D.energy + stateMean equipment D.apparatus.A

/-- Each native evolution uses the same apparatus, generator control and
last-unit interval as the physical recovery. -/
abbrev RecoveryDrive := (j : Native.Index x) →
  Native.Driven j D.apparatus (fun s => (c.mass * D.shape (s / c.length)) • D.control)
    0 c.length

def nativeRecoveryPull (drive : RecoveryDrive D) (j : Native.Index x) : Pull x.H Qubit :=
  D.fresh ∘ pullOp ((drive j).U c.length) ∘ D.apparatus.split.right.pull ∘ D.decoder.pull

/-- Fix the native drives before supplying the input. The installed
field request uses the reached stock, the peak of the total means and
the integrated absolute mean work of the physical recovery. -/
def recoverGranted (rule : Admission.Rule x) : Prop :=
  ∃ drive : RecoveryDrive D, ∀ ρ : State W.input, ∃ stock : State x.H,
    Reduced (W.reached (t - 1)) ρ stock ∧
    (∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ e, recoveryMean D ρ u e) ∧
    ∃ peak, IsLUB {e | ∃ u ∈ Set.Icc (0 : ℝ) 1, recoveryMean D ρ u e} peak ∧
      ∃ channel : Channel x.H Qubit, (∀ X, channel.pull X = recoveryPull D X) ∧
        ∃ clock : Spectrum Qubit,
          let req := Admission.fieldRequest stock channel clock [recoveryControl D] peak (D.work ρ)
          rule.operate (.recover i R κ t) req (fun family =>
            ∀ j X, ((family j).event req.history Set.univ).pull X = nativeRecoveryPull D drive j X)

/-- The same installed request gives the physical call on every reached
stock, with its original peak, work and compressed control. -/
theorem recoverGranted.call {rule : Admission.Rule x} (h : recoverGranted D rule)
    (ρ : State W.input) :
    ∃ stock : State x.H, Reduced (W.reached (t - 1)) ρ stock ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1, ∃ e, recoveryMean D ρ u e) ∧
      ∃ peak, IsLUB {e | ∃ u ∈ Set.Icc (0 : ℝ) 1, recoveryMean D ρ u e} peak ∧
        rule.call (.recover i R κ t) stock (recoveryPull D) peak (D.work ρ) [recoveryControl D] := by
  obtain ⟨_, granted⟩ := h
  obtain ⟨stock, reached, mean, peak, bound, channel, pull, clock, operated⟩ := granted ρ
  exact ⟨stock, reached, mean, peak, bound, channel, pull, clock, operated.1⟩

theorem recoveryResult : D.result = W.reached (t - 1) ∘ recoveryPull D := by
  funext X
  simp only [BH.InternalRead.result, BH.InternalRead.on, recoveryPull, Function.comp_apply, one_mul]

/-- All permissions belong to the very columns used in capture and the
write and recovery witnesses on which the field estimates are tested. -/
structure Grants (rule : Admission.Rule x) (A : BH.Occupation B) (b : Radius) : Prop where
  growing : ∀ᶠ R in atTop, ∀ h i, loadGranted rule true (A.cols i R h)
  fixed : ∀ᶠ κ in atTop, ∀ᶠ R in atTop, ∀ i h, loadGranted rule false (A.fixedColumns i κ R h)
  write : ∃ C > (0 : ℝ), ∀ᶠ κ in atTop, ∀ i,
    ∀ gap ∈ Set.Ioo (0 : ℝ) (BH.sourceEnd B.pair i),
    ∀ ε > (0 : ℝ), ∀ q > (0 : ℝ), ∀ᶠ R in atTop,
      ∃ h : A.fixedRange κ R, ∃ W : BH.FreshWrite (A.fixedColumns i κ R h),
        loadGranted rule false (A.fixedColumns i κ R h) ∧
        replaceGranted W rule (R^(-1+ε)) ∧
        ∀ t ∈ BH.preopen B i R gap, ∃ D : BH.InternalRead W b t,
          BH.newBitTests D (R^(-1+ε)) (R^(-2+ε)) (R^(-q)) C ∧ recoverGranted D rule

theorem Grants.freshTests {rule : Admission.Rule x} {A : BH.Occupation B} {b : Radius}
    (h : Grants rule A b) : BH.FreshTests A b := by
  obtain ⟨C, hC, tail⟩ := h.write
  refine ⟨C, hC, ?_⟩
  filter_upwards [tail] with κ fixed
  intro i gap hg ε hε q hq
  filter_upwards [fixed i gap hg ε hε q hq] with R hr
  obtain ⟨hf, W, _, granted, read⟩ := hr
  refine ⟨hf, W, replaceGranted.energyChange W granted, ?_⟩
  intro t ht
  obtain ⟨D, test, _⟩ := read t ht
  exact ⟨D, test⟩

end QG.Canonical.WriteAccess
