import QG.Canonical.Stations

/-! Pilot access for Theorem 16(iii). The grants use the stages, conditional stocks and
whole pilot law of one network for Theorems 9 and 10. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal

namespace QG.Canonical.PilotAdmission
open ScalarModel ScalarModel.Shares ScalarModel.Null Canonical.Stations
open ScalarModel.Stations (Record prefixRecord)

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
variable {e : Background x} {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}
variable {N : ℕ} {L C : ℝ}

abbrev RequestHistory := ℕ × (ℕ → ℝ)
abbrev StageInstrument (x : Realized c) := Instrument x.H x.H RequestHistory ℕ
abbrev Grant (x : Realized c) := ℕ → ℝ → Fin 5 → Fin 6 → Request x.H → Prop

/-- Exact discrete readings in the prescription's measurable history type.
The length makes padding distinct from an observed zero. -/
def history (i : Fin 6) (r : Record) : RequestHistory :=
  (i.val, fun j => if hj : j < i.val then (r ⟨j, hj.trans i.isLt⟩ : ℝ) else 0)

variable (T : PilotPlan w P N L C)

def branch (i : Fin 6) (r : Record) (result : ℕ) : Op x.H :=
  let a := T.arms i r
  if T.authorized i r then a.branch result
  else if result = 0 then unitaryOp (x.wait (L*(a.stop-a.start))) else 0

def resultCount (i : Fin 6) (r : Record) : ℕ :=
  if T.authorized i r then (T.arms i r).P else 1

def interstageWait (r : Record) (i : Fin 6) : Pull x.H x.H :=
  let last := if i.val = 0 then T.ready else (T.arms ⟨i.val-1, by omega⟩ r).stop
  waitMap x (L*((T.arms i r).start-last))

def eventPull (I : Fin 6 → StageInstrument x) (r : Record) (i : Fin 6) : Pull x.H x.H :=
  interstageWait T r i ∘ ((I i).event (history i r) {r i}).pull

def prefixPull (I : Fin 6 → StageInstrument x) (r : Record) (i : Fin 6) : Pull x.H x.H :=
  (List.ofFn fun j : Fin 6 => if j < i then eventPull T I r j else id).foldr
    Function.comp (interstageWait T r i)

def completePull (I : Fin 6 → StageInstrument x) (r : Record) : Pull x.H x.H :=
  (List.ofFn (eventPull T I r)).foldr Function.comp
    (waitMap x (L*(T.finish-(T.arms 5 r).stop)))

/-- The kernel is fixed before the input and uses the canonical padded records.
The singleton zero at a veto is the unitary wait, with the same schedule. -/
structure InstrumentLaw (I : Fin 6 → StageInstrument x) : Prop where
  events : ∀ i, ∀ r ∈ T.records.image (fun r => prefixRecord r i),
    ∀ D : Set ℕ, MeasurableSet D → ∀ B,
      ((I i).event (history i r) D).pull B =
        ∑ m ∈ Finset.range (resultCount T i r), if m ∈ D then oneKraus (branch T i r m) B else 0
  preceding : ∀ i, ∀ r ∈ T.records.image (fun r => prefixRecord r i),
    prefixPull T I r i = oneKraus (T.prior r i)
  complete : ∀ r ∈ T.records, completePull T I r = oneKraus (T.outcome r)

def prefixWeight (ρ : State x.H) (i : Fin 6) (r : Record) : ℝ :=
  (ρ.read (oneKraus (T.prior r i) 1)).re

def Reached (ρ : State x.H) (i : Fin 6) (r : Record) (stock : State x.H) : Prop :=
  0 < prefixWeight T ρ i r ∧
    ∀ B, ρ.read (oneKraus (T.prior r i) B) = prefixWeight T ρ i r • stock.read B

/-- Free phase levels on the actual arm register used by its weights and
readout. The charge still applies if this stage waits under a veto. -/
structure PhaseLevels (i : Fin 6) (r : Record) where
  spectrum : Spectrum (Register (Fin (T.arms i r).P))
  level : Fin (T.arms i r).P → ℝ
  /-- Use a degenerate phase register so the readout has the prescribed relative phases. -/
  degenerate : ∀ j, level j = 0
  graph : ∀ j, Graph spectrum.operator (ket j) (level j • ket j)
  free : ∀ j t, spectrum.bounded (forward c.hbar t) (ket j) = forward c.hbar t (level j) • ket j

def sectorPrefix (i : Fin 6) (r : Record) (j : Fin (T.arms i r).P) (t : ℝ) : Pull x.H x.H :=
  let a := T.arms i r
  pullOp (if T.authorized i r then a.U j t else x.wait (t-L*a.start))

def stageWork (i : Fin 6) (r : Record) (stock : State x.H) (t : ℝ) : ℝ≥0∞ :=
  let a := T.arms i r
  ∑ j : Fin a.P, ENNReal.ofReal (a.weights j ^ 2) *
    billedWork (pilotDrive T i r j) (sectorPrefix T i r j) stock (L*a.start) (L*a.stop) t

def stageVariation (i : Fin 6) (r : Record) (t : ℝ) : ℝ≥0∞ :=
  let a := T.arms i r
  ∑ j : Fin a.P, ENNReal.ofReal (a.weights j ^ 2) *
    switchVariation (pilotDrive T i r j) (L*a.start) (L*a.stop) t

def request (i : Fin 6) (r : Record) (β : P.box) (stock : State x.H)
    (I : StageInstrument x) (peak : ℝ) : Request x.H where
  port := x.H
  outcome := ℕ
  background := P.z β.val
  stock := stock
  history := history i r
  clock := x.D.energy
  controls := if T.authorized i r then List.ofFn (pilotDrive T i r) else []
  peak := peak
  work := (stageWork T i r stock (L*(T.arms i r).stop)).toReal
  proposed := I

/-- The price is an upper bound on the actual free and controlled charge
of each reached phase mixture. The prefix work is also the corresponding
summand of `pilotPowerBill` after restoring the record probability. -/
structure Quote (i : Fin 6) (r : Record) (levels : PhaseLevels T i r)
    (ρ stock : State x.H) (peak : ℝ) : Prop where
  reached : Reached T ρ i r stock
  incomingFinite : stock.mean x.D.energy ≠ ⊤
  peak : ∀ t ∈ Set.Icc (L*(T.arms i r).start) (L*(T.arms i r).stop),
    let a := T.arms i r
    ∃ current : Fin a.P → State x.H,
      (∀ j, Reduced (sectorPrefix T i r j t) stock (current j) ∧ (current j).mean x.D.energy ≠ ⊤) ∧
      (∑ j, a.weights j ^ 2 *
        (stateMean (current j) x.D.energy + levels.level j +
          ((current j).read (pilotDrive T i r j t)).re)) ≤ peak
  variation : stageVariation T i r (L*(T.arms i r).stop) ≠ ⊤
  work : ∀ t, stageWork T i r stock t ≤ stageVariation T i r t
  bill : ∀ j t,
    let a := T.arms i r
    billedWork (pilotDrive T i r j) (pilotPowerPrefix T i r j) ρ (L*a.start) (L*a.stop) t =
      ENNReal.ofReal (prefixWeight T ρ i r) *
        billedWork (pilotDrive T i r j) (sectorPrefix T i r j) stock (L*a.start) (L*a.stop) t

/-- The charged instrument is granted on every positive-weight prefix,
including a wait following a refusal. Mask choices occur after this draw. -/
def OnInput (grant : Fin 6 → Request x.H → Prop) (I : Fin 6 → StageInstrument x)
    (levels : ∀ i r, PhaseLevels T i r) (β : P.box) (ρ : State x.H) (base : ℝ) : Prop :=
  PilotPrice T ρ base ∧ ∀ i, ∀ r ∈ T.records.image (fun r => prefixRecord r i),
    0 < prefixWeight T ρ i r → ∃ stock peak,
      Quote T i r (levels i r) ρ stock peak ∧ grant i (request T i r β stock (I i) peak)

def OnNetwork (U : Network w S P) (grant : Grant x) : Prop :=
  ∀ᶠ n in atTop, ∀ L h d,
    let A := U.system n L h
    let T := A.pilot d
    ∃ I : Fin 6 → StageInstrument x, InstrumentLaw T I ∧
      ∃ levels : ∀ i r, PhaseLevels T i r,
        ∀ β : P.box,
          let W := A.write β
          let base := stateMean W.field x.D.energy
          (∀ input : State (U.k n).Message, ∀ ρ, Reduced (atPilot T W) input ρ →
            OnInput T (grant n L d) I levels β ρ base) ∧
          (∃ blank : State x.H, Reduced (waitMap x (L*T.ready)) W.field blank ∧
            OnInput T (grant n L d) I levels β blank base)

end QG.Canonical.PilotAdmission
