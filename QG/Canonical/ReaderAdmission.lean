import QG.Canonical.Stations

/-! Reader access for Theorem 16(iii). The installed Theorems 9–10 reader operates on the
reached pilot stock, with its full field, apparatus and public record. -/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal

namespace QG.Canonical.ReaderAdmission

open ScalarModel ScalarModel.Shares ScalarModel.Null Canonical.Stations
open ScalarModel.Stations (Record)

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
variable {e : Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
variable {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}
variable {C₅ : Encoder} {E : Code k C₅} {β : P.box}

abbrev RequestHistory := ℕ × (ℕ → ℝ)
abbrev Grant (x : Realized c) := ℕ → ℝ → Fin 5 → Mask → Request x.H → Prop

/-- Preserve all six public readings as coordinates in the request history. -/
def history (r : Record) : RequestHistory :=
  (6, fun j => if hj : j < 6 then (r ⟨j, hj⟩ : ℝ) else 0)

theorem history_measurable : Measurable history := measurable_of_countable history

theorem history_value (r : Record) (j : Fin 6) : (history r).2 j.val = (r j : ℝ) := by
  simp [history, j.isLt]

variable (D : Reader w S A T)

abbrev ReaderInstrument :=
  Instrument x.H D.lab.H RequestHistory Unit

/-- The whole free charge on the reader apparatus. Its equipment leg
remains charged while the drive is off. -/
structure FreeCharge where
  total : Spectrum D.lab.H
  free : ∀ t, total.bounded (forward c.hbar t) = unitaryOp (D.lab.free t)
  mean : ∀ σ ρ τ, Reduced D.lab.split.left.pull σ ρ → Reduced D.lab.split.right.pull σ τ →
    σ.mean total = ρ.mean x.D.energy + τ.mean D.lab.A

def readerPrefix (M : Mask) (r : Record) (t : ℝ) : Pull x.H D.lab.H :=
  D.init ∘ pullOp (D.U M r t)

def work (M : Mask) (r : Record) (stock : State x.H) (t : ℝ) : ℝ≥0∞ :=
  billedWork (receiveDrive D M r) (readerPrefix D M r) stock (L*T.finish) (L*P.time) t

/-- Retaining the whole outgoing laboratory makes the stock and the
collector reductions use the same instrument. -/
def InstrumentLaw (I : Mask → ReaderInstrument D) : Prop :=
  ∀ M, ∀ r ∈ T.records, ∀ B,
    ((I M).event (history r) Set.univ).pull B = readerPrefix D M r (L*P.time) B

def request (Q : FreeCharge D) (I : Mask → ReaderInstrument D) (β : P.box)
    (M : Mask) (r : Record) (stock : State x.H) (peak : ℝ) : Request x.H where
  port := D.lab.H
  outcome := Unit
  background := P.z β.val
  stock := stock
  history := history r
  clock := Q.total
  controls := [fun t => D.init (receiveDrive D M r t)]
  peak := peak
  work := (work D M r stock (L*P.time)).toReal
  proposed := I M

def Reached (pilot stock : State x.H) (r : Record) : Prop :=
  0 < T.probability pilot r ∧
    ∀ B, pilot.read (oneKraus (T.outcome r) B) =
      T.probability pilot r • stock.read B

/-- The quote measures the actual branch at every partial time. The
experiment's work bound is on the probability-weighted sum of the bills. -/
structure Quote (Q : FreeCharge D) (M : Mask) (r : Record)
    (pilot stock : State x.H) (peak : ℝ) : Prop where
  reached : Reached (T := T) pilot stock r
  partialPower : PowerTrace (receiveDrive D M r) (readerPrefix D M r) (L*T.finish) (L*P.time)
  finiteWork : work D M r stock (L*P.time) ≠ ⊤
  peak : ∀ t ∈ Set.Icc (L*T.finish) (L*P.time),
    ∃ (σ : State D.lab.H) (ρ : State x.H) (τ : State D.lab.equipment),
      Reduced (readerPrefix D M r t) stock σ ∧
      Reduced D.lab.split.left.pull σ ρ ∧ Reduced D.lab.split.right.pull σ τ ∧
      σ.mean Q.total ≠ ⊤ ∧ stateMean σ Q.total + |(σ.read (receiveDrive D M r t)).re| ≤ peak

theorem Reached.prefixRead {pilot stock : State x.H} {r : Record}
    (h : Reached (T := T) pilot stock r) (M : Mask) (t : ℝ) (B : Op D.lab.H) :
    pilot.read (oneKraus (T.outcome r) (readerPrefix D M r t B)) =
      T.probability pilot r • stock.read (readerPrefix D M r t B) :=
  h.2 _

theorem Reached.partialWork {pilot stock : State x.H} {r : Record}
    (h : Reached (T := T) pilot stock r) (M : Mask) (t : ℝ) :
    billedWork (receiveDrive D M r) (fun s => oneKraus (T.outcome r) ∘ readerPrefix D M r s)
        pilot (L*T.finish) (L*P.time) t =
      ENNReal.ofReal (T.probability pilot r) * work D M r stock t := by
  let p := T.probability pilot r
  have hp : 0 ≤ p := h.1.le
  let V := receiveDrive D M r
  let Φ := readerPrefix D M r
  have read (s : ℝ) (B : Op D.lab.H) :
      (pilot.read ((oneKraus (T.outcome r) ∘ Φ s) B)).re = p * (stock.read (Φ s B)).re := by
    rw [Function.comp_apply, h.2]
    simp [p, Complex.real_smul]
  have power (s : ℝ) :
      inputPower V (fun u => oneKraus (T.outcome r) ∘ Φ u) pilot s = p * inputPower V Φ stock s := by
    rw [inputPower, read, inputPower, mul_max_of_nonneg _ _ hp, mul_zero]
  have operatorScale (s : ℝ) :
      operatorInputPower V (fun u => oneKraus (T.outcome r) ∘ Φ u) pilot s =
        p * operatorInputPower V Φ stock s := by
    unfold operatorInputPower
    exact read s _
  change billedWork V (fun s => oneKraus (T.outcome r) ∘ Φ s) pilot _ _ _ =
    ENNReal.ofReal p * billedWork V Φ stock _ _ _
  simp only [billedWork, inputWork, operatorInputWork, power, operatorScale, ENNReal.ofReal_mul hp,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_max]

theorem actualReceiverWeight (W : Writer w S P A E β L C) (ρ : State k.Message)
    {pilot stock : State x.H} {r : Record} (hp : Reduced (atPilot T W) ρ pilot)
    (hr : Reached (T := T) pilot stock r) (M : Mask) (t : ℝ) :
    billedWork (receiveDrive D M r) (receivePowerPrefix D W M r) ρ (L*T.finish) (L*P.time) t =
      ENNReal.ofReal (T.probability pilot r) * work D M r stock t := by
  change billedWork (receiveDrive D M r)
    (fun s => atPilot T W ∘ (oneKraus (T.outcome r) ∘ readerPrefix D M r s))
      ρ (L*T.finish) (L*P.time) t = _
  rw [billedWork_reduced _ _ _ _ _ hp]
  exact hr.partialWork D M t

/-- Read any retained pilot records with the observer selected on each
record. The terms still carry their original probabilities. -/
def finalRead (I : Mask → ReaderInstrument D) (M : Mask) (records : Set Record)
    (B : ↥T.records → Op D.lab.H) : Op x.H :=
  ∑ r : ↥T.records, if r.val ∈ records then
    oneKraus (T.outcome r.val) (((I M).event (history r.val) Set.univ).pull (B r))
  else 0

theorem collectFinal {I : Mask → ReaderInstrument D} (h : InstrumentLaw D I)
    (M : Mask) (B : Op D.output) :
    finalRead D I M Set.univ (fun r => D.lab.split.right.pull (D.blockRead B r)) =
      (D.collect M).pull B := by
  rw [D.read]
  simp only [finalRead, Set.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro r _
  rw [h M r.val r.property]
  rfl

def OnInput (grant : Mask → Request x.H → Prop) (Q : FreeCharge D)
    (I : Mask → ReaderInstrument D) (β : P.box) (pilot : State x.H) : Prop :=
  ∀ M, ∀ r ∈ T.records, 0 < T.probability pilot r → ∃ stock peak,
    Quote D Q M r pilot stock peak ∧ grant M (request D Q I β M r stock peak)

/-- Use the actual writer output and, on the separate blank trial,
the actual freely advanced blank. Both enter the same reader family. -/
def OnNetwork (U : Network w S P) (grant : Grant x) : Prop :=
  ∀ n L h d,
    let A := U.system n L h
    let T := A.pilot d
    let D := A.get d
    ∃ (Q : FreeCharge D) (I : Mask → ReaderInstrument D), InstrumentLaw D I ∧
      ∀ β : P.box,
        let W := A.write β
        (∀ ρ : State (U.k n).Message, ∃ pilot : State x.H, Reduced (atPilot T W) ρ pilot ∧
          OnInput D (grant n L d) Q I β pilot) ∧
        (∃ blank : State x.H, Reduced (waitMap x (L*T.ready)) W.field blank ∧
          OnInput D (grant n L d) Q I β blank)

end QG.Canonical.ReaderAdmission
