import QG.ScalarModel.Entanglement
import QG.ScalarModel.Transport
import QG.ScalarModel.BlackHoles.Harvest
import QG.Canonical.Native
import QG.Canonical.LabAdmission
import QG.Witness.StockTransfer

/-! Volume V · One deterministic prescription at the reached input. A public command
precedes both the proposed instrument and the bill returned for it. -/

noncomputable section
open MeasureTheory
open scoped Classical
namespace QG.Canonical.Admission
open ScalarModel Witness

variable {c : Constants} {x : Realized c}

abbrev Record := ℕ × (ℕ → ℝ)

/-- Settings common to both bare choices. The finite draw index below
is stored before comparing any of the output tests. -/
structure Stage where
  order : ℕ
  resolution : ℕ
  tolerance : ℝ
  gap : ℝ
  radius : ℝ

inductive Command where
  | trigger (size : ℕ) (preset : Lab.Program)
  | drive (stage : Stage) (pulse : Bool) (draw : ℕ)
  | write (profile : Test) (amplitude radius scale : ℝ) (size : ℕ) (length : ℝ)
      (equipment : Hilbert) (supplied : Op equipment → ℂ)
  | pilot (profile : Test) (amplitude radius scale : ℝ)
      (size : ℕ) (length : ℝ) (disk : Fin 5) (step : Fin 6)
  | receive (profile : Test) (amplitude radius scale : ℝ)
      (size : ℕ) (length : ℝ) (disk : Fin 5) (mask : Finset (Fin 5))
  | exchange (F : ScalarModel.BH.Barrier) (bands : ScalarModel.BH.Body.Span F)
      (radius start stop tolerance : ℝ) (pulse late physical diagonal : Bool)
  | idle (radius date : ℝ) (pulse : Bool)
  | offer (size : ℕ) (program : Lab.Program) (time : ℝ)
  | terminal (size : ℕ) (program : Lab.Program) (useAt : Lab.Use) (start stop : ℝ)
  | prepare (wave : Label) (scale : ℝ)
  | weigh (wave : Label) (scale : ℝ)
  | delay (wave : Label) (scale time : ℝ)
  | phase (wave test : Label) (scale delay : ℝ)
  | reset (l : Paths.Layout) (r L : ℝ) (packet : Paths.Slot → ℝ → ℝ)
      (axes : Paths.Slot → Label) (collar : ℝ → ℝ)
  | path (l : Paths.Layout) (r L : ℝ) (packet : Paths.Slot → ℝ → ℝ)
      (axes : Paths.Slot → Label) (collar : ℝ → ℝ) (errors : Paths.Path → Test) (delay : ℝ)
  | load (pulse growing : Bool) (radius frequency : ℝ)
  | replace (pulse : Bool) (radius frequency : ℝ)
  | recover (pulse : Bool) (radius frequency date : ℝ)
  | supplied (setting : Command) (source : Hilbert) (stock : Op source → ℂ)

abbrev Decision (x : Realized c) :=
  Command → Label → State x.H → Record → Option (Request x.H)

/-- A request describes the returned experiment. The stock, background and earlier
observations are fixed before the request. -/
def Selects (D : Decision x) (k : Command) (r : Request x.H) : Prop :=
  D k r.background r.stock r.history = some r

/-- Measurability includes a refusal and both numerical prices. The
selected normal instruments themselves carry their event kernels. -/
def observable (D : Decision x) : Prop :=
  ∀ (Y : Type) [MeasurableSpace Y] [StandardBorelSpace Y]
    (V : Ensemble x.H Y) (k : Command) (b : Label) (u : Y → Record), Measurable u →
    let q := fun y => D k b (V.state y) (u y)
    MeasurableSet {y | q y = none} ∧
    Measurable (fun y => ((q y).map Request.peak).getD 0) ∧
    Measurable (fun y => ((q y).map Request.work).getD 0)

/-- Two separately requested trials start on the product of their
specified stocks. All joint observations within a trial use its own
single instrument, even for distinct output tests. -/
structure Separate (r s : Request x.H) where
  H : Hilbert
  input : Split x.H x.H H
  stock : State H
  prepared : productState input r.stock s.stock stock
  output : Hilbert
  ports : Split r.port s.port output
  run : Instrument H output (Record × Record) (r.outcome × s.outcome)
  events : ∀ A B, MeasurableSet A → MeasurableSet B → ∀ P Q,
    ((run.event (r.history,s.history) (A ×ˢ B)).pull (ports.left.pull P * ports.right.pull Q)) =
      input.left.pull ((r.proposed.event r.history A).pull P) *
        input.right.pull ((s.proposed.event s.history B).pull Q)

structure Rule (x : Realized c) where
  answer : Decision x
  /-- A supplied quantum input is a port, not a classical control.
  Select its entire channel before any logical state or idle. -/
  circuit : Command → Label → Record → ∀ H K : Hilbert, Option (Channel H K)
  /-- Fix the whole native family at the same key, only for a selected circuit. -/
  circuitTable : ∀ k b u (H K : Hilbert) (V : Channel H K),
    circuit k b u H K = some V → Native.Index x → Channel H K
  visible : Command → Label → Record → ∀ K : Hilbert, Algebra K
  /-- One registered family per installed instrument, fixed before
  input, earlier records, events and probes. -/
  table : Command → Label → ∀ (K : Hilbert) (Y : Type) [MeasurableSpace Y]
    [StandardBorelSpace Y], Instrument x.H K Record Y → Native.Index x →
      Instrument x.H K Record Y
  inputs : ∀ k b ρ u r, answer k b ρ u = some r →
    r.background = b ∧ r.stock = ρ ∧ r.history = u
  presentation : ∀ k b ρ σ u, SameState ρ σ →
    answer k b σ u = (answer k b ρ u).map (fun r => {r with stock := σ})
  measurable : observable answer
  available : ∀ r, x.θ.available r = true ↔ ∃ k, Selects answer k r
  separate : ∀ k l r s, Selects answer k r → Selects answer l s → Separate (x := x) r s

variable (D : Rule x)

def Rule.grant (k : Command) (r : Request x.H) := Selects D.answer k r

def Rule.family (k : Command) (r : Request x.H) : Native.Family x r :=
  D.table k r.background r.port r.outcome r.proposed

def Rule.operate (k : Command) : Native.Grant x :=
  fun r spec => D.grant k r ∧ spec (D.family k r)

def Rule.trigger : LabAdmission.TriggerGrant x := fun j s => D.grant (.trigger j s)

theorem Rule.installed {k : Command} {r : Request x.H} (h : D.grant k r) : Installed x r :=
  (installedIff r).mpr ((D.available r).mpr ⟨k,h⟩)

theorem Rule.unique {k : Command} {r s : Request x.H} (hr : D.grant k r) (hs : D.grant k s)
    (bg : r.background = s.background) (stock : SameState r.stock s.stock)
    (past : r.history = s.history) : s = {r with stock := s.stock} := by
  unfold Rule.grant Selects at hr hs
  rw [← bg, ← past, D.presentation _ _ _ _ _ stock, hr] at hs
  exact (Option.some.inj hs).symm

theorem Rule.representative {k : Command} {r : Request x.H} (h : D.grant k r)
    (σ : State x.H) (eq : SameState r.stock σ) : D.grant k {r with stock := σ} := by
  change D.answer k r.background σ r.history = _
  rw [D.presentation _ _ _ _ _ eq, show D.answer k _ _ _ = some r from h]
  rfl

include D in
theorem Rule.stable : StockStable x := by
  intro r ρ σ h
  rw [installedIff, installedIff, D.available, D.available]
  exact ⟨fun ⟨k,hk⟩ => ⟨k,D.representative (r := {r with stock := ρ}) hk σ h⟩,
    fun ⟨k,hk⟩ => ⟨k,D.representative (r := {r with stock := σ}) hk ρ (fun B => (h B).symm)⟩⟩

/-- The measurable control acts on the actual posterior after the
preceding operations. -/
theorem Rule.used {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
    (V : Ensemble x.H Y) (k : Command) (r : Request x.H) (u : Y → Record)
    (hu : Measurable u)
    (h : ∀ᵐ y ∂V.law, D.grant k {r with history := u y, stock := V.state y}) :
    Used x V r u (controlled r.proposed u hu) :=
  (usedIff hu).mpr (h.mono fun _ hy => D.installed hy)

/-- The common end action, chart changes and record laws are required
alongside the grants for the actual uses. -/
def compatible (x : Realized c) :=
  Consistent x.H ∧ Transport.reached x.H ∧ Transport.independent x.H ∧
    Transport.endAction x ∧ Transport.transportSections x ∧ Transport.changeGauge x

end QG.Canonical.Admission
