import QG.ScalarModel.BlackHoles.Harvest
import QG.Witness.Processing

/-! Compare the simultaneous transfer, including the reset field, before either receiver
discards a register. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace Classical

namespace QG.Canonical.TrainTransfer
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.RecordTape

variable {c : Constants} {x : Realized c} {n : ℕ}

/-- One partition of the observation dates. Complete cells are the cells
between the two interior margins. The right-closed convention agrees
with RecordTape.Tape.through, including dates at cuts. -/
structure Cells (T : ℝ) where
  count : ℕ
  cut : Fin (count + 1) → ℝ
  ordered : StrictMono cut
  start : cut 0 = 0
  finish : cut (Fin.last count) = T
  margin : ℝ
  mesh : ℝ
  interior : 0 < margin ∧ 2 * margin < T
  fine : ∀ i : Fin count, cut i.succ - cut i.castSucc ≤ mesh
  margins : margin ∈ Set.range cut ∧ T - margin ∈ Set.range cut

def Cells.covers {T : ℝ} (C : Cells T) (y : ℝ) : Prop :=
  ∃ i : Fin C.count, C.margin ≤ C.cut i.castSucc ∧ C.cut i.succ ≤ T - C.margin ∧
    y ∈ Set.Ioc (C.cut i.castSucc) (C.cut i.succ)

def Cells.hasCuts {T : ℝ} (C : Cells T) (requested : Finset ℝ) : Prop :=
  (∀ y ∈ requested, y ∈ Set.range C.cut) ∧
  (T = 100 → (20 : ℝ) ∈ Set.range C.cut ∧ (80 : ℝ) ∈ Set.range C.cut)

def site (T R : ℝ) (band : BandPackets) (k : ℕ) : ℝ := T - k * band.sep / R^2

/-- The ladder creates the packet with phase 1 in the passive exchange. -/
def packetQ (f : Amp) : Amp := (Complex.I / Real.sqrt 2) • f
def packetP (f : Amp) : Amp := (-(Real.sqrt 2 : ℂ)⁻¹) • f

def uncovered {tape : Tape} (bands : Fin n → BandPackets)
    (address : Fin tape.n → ModeIndex × Fin n × ℕ) (j : ModeIndex) (b : ℝ) : ℝ :=
  (volume : Measure ℝ).real (Set.Icc (1/b) b \
    ⋃ a : Fin tape.n, ⋃ (_ : (address a).1 = j), tsupport (bands (address a).2.1).g)

def uncoveredAt {tape : Tape} (bands : Fin n → BandPackets)
    (address : Fin tape.n → ModeIndex × Fin n × ℕ) (j : ModeIndex) (b y η : ℝ) : ℝ :=
  (volume : Measure ℝ).real (Set.Icc (1/b) b \
    ⋃ a : Fin tape.n, ⋃ (_ : (address a).1 = j ∧ |tape.time a-y| ≤ η),
      tsupport (bands (address a).2.1).g)

def accepted (tape : Tape) (a : Fin tape.n → ℕ) : Prop :=
  ∀ j, a j+1 < tape.digits j

def overflow (tape : Tape) : Op tape.H :=
  ∑ a : tape.String, if ∃ j, (a j).val+1 = tape.digits j then diag a else 0

def whiteSpan (packet : Fin n → Amp) (P : Amp → Amp) : Prop :=
  let basis := fun (a : Fin n × Bool) =>
    QG.ScalarModel.BH.Body.whiteAxis (if a.2 then Complex.I • packet a.1 else packet a.1)
  ∀ v, RealSection v → RealSection (P v) ∧
    (∃ b : Fin n × Bool → ℝ, P v =ᵐ[volume] ∑ j, b j • basis j) ∧
    ∀ j, pairAmp (basis j) (v-P v) = 0

/-- The passive exchange uses the exact packet phases in the original
physical field coordinates. The other reset conjugates it by the Wick
phase contracted on both white quadratures of those same packets. -/
structure Reset (x : Realized c) (packet : Fin n → Amp) where
  memory : Hilbert
  carrier : Hilbert
  split : Split x.H memory carrier
  basis : (Fin n → ℕ) → memory.E
  unit : ∀ a b, ⟪basis a,basis b⟫_ℂ = if a = b then 1 else 0
  total : Dense (Submodule.span ℂ (Set.range basis) : Set memory.E)
  coherent : (Fin n → ℂ) → memory.E
  coefficients : ∀ z a, ⟪basis a,coherent z⟫_ℂ = ∏ j, z j ^ a j / Real.sqrt (a j).factorial
  exchange : Unitary carrier carrier
  passive : ∀ f, Amplitude f → ∀ z,
    let old := fun j => pairAmp (packet j) f
    let reset := f + ∑ j, (z j-old j) • packet j
    exchange (split.pair (x.J (x.F.expVec f)) (coherent z)) =
      split.pair (x.J (x.F.expVec reset)) (coherent old)
  project : Amp → Amp
  projected : whiteSpan packet project
  phase : Unitary x.H x.H
  wick : ∀ v, Tendsto (fun k : ℕ => x.J ((x.θ.boundary.cut.joint k).bounded
    (fun a => forward c.hbar 1 (QG.ScalarModel.BH.Body.wickAction x project a)) (x.J.symm v)))
    atTop (𝓝 (phase v))

def Reset.finish {packet : Fin n → Amp} (A : Reset x packet) (physical : Bool)
    (v : x.H.E) : A.carrier.E :=
  let fresh := A.split.pair v (A.basis 0)
  if physical then
    let phase := A.split.left.pull (unitaryOp A.phase)
    phase (A.exchange (phase.adjoint fresh))
  else A.exchange fresh

/-- Both columns are compared before the common register processing, which
retains the same local body channel and the tape's overflow letters. -/
structure WholeTrain {tape : Tape} {K L : Hilbert} (packet : Fin tape.n → Amp)
    (body : Channel x.H K) (bank : Split tape.H K L) (joint : Channel x.H L)
    (frameTape : Channel x.H tape.H) (shell : Algebra x.H) (U : Iso Letters x.H) (ε : ℝ) where
  reset : Reset x packet
  physical : Bool
  actual : Iso x.H reset.carrier
  localActual : ∀ C ∈ commutant shell, ∀ v, actual (C v) = reset.split.left.pull C (actual v)
  ideal : Iso x.H reset.carrier
  idealAction : ∀ v, ideal v = reset.finish physical v
  readTape : Channel reset.memory tape.H
  numbers : ∀ a b : tape.String,
    accepted tape (fun j => (a j).val) → accepted tape (fun j => (b j).val) →
    readTape.pull (mu a b) = outer (reset.basis (fun j => (a j).val))
      (reset.basis (fun j => (b j).val))
  flags : ∀ a, readTape.pull (overflow tape) (reset.basis a) =
    if accepted tape a then 0 else reset.basis a
  readJoint : Channel reset.carrier L
  localRead : ∀ P Q, readJoint.pull (bank.left.pull P * bank.right.pull Q) =
    reset.split.right.pull (readTape.pull P) * reset.split.left.pull (body.pull Q)
  actualRead : ∀ P, isometry actual (readJoint.pull P) = joint.pull P
  frameRead : ∀ P, joint.pull (bank.left.pull P) = frameTape.pull P
  framePhase : Unitary x.H x.H
  localPhase : unitaryOp framePhase ∈ shell
  inversePhase : physical = false →
    let actualInverse := unitaryOp framePhase.symm
    let idealInverse := unitaryOp reset.phase.symm
    2 * ‖(actualInverse - idealInverse).comp U.toContinuousLinearMap‖ ≤ ε ∧
    ‖actualInverse x.o - idealInverse x.o‖ ≤ ε
  column : 2 * ‖(actual.comp U).toContinuousLinearMap -
    (ideal.comp U).toContinuousLinearMap‖ ≤ ε
  blank : ‖actual x.o-ideal x.o‖ ≤ ε

/-- Express the ordinary frame matrix in the physical input coordinates. -/
def WholeTrain.frameOp {tape : Tape} {K L : Hilbert} {packet : Fin tape.n → Amp}
    {body : Channel x.H K} {bank : Split tape.H K L} {joint : Channel x.H L}
    {frameTape : Channel x.H tape.H} {shell : Algebra x.H} {U : Iso Letters x.H} {ε : ℝ}
    (A : WholeTrain packet body bank joint frameTape shell U ε) (B : Op x.H) : Op x.H :=
  if A.physical then B else pullOp A.framePhase B

theorem WholeTrain.complete {tape : Tape} {K L : Hilbert} {packet : Fin tape.n → Amp}
    {body : Channel x.H K} {bank : Split tape.H K L} {joint : Channel x.H L}
    {frameTape : Channel x.H tape.H} {shell : Algebra x.H} {U : Iso Letters x.H} {ε : ℝ}
    (A : WholeTrain packet body bank joint frameTape shell U ε) :
    completeError (QG.Witness.process A.readJoint (A.actual.comp U))
      (QG.Witness.process A.readJoint (A.ideal.comp U)) ≤ ε :=
  (QG.Witness.processedDistance A.readJoint (A.actual.comp U) (A.ideal.comp U) Set.univ).trans
    A.column

end QG.Canonical.TrainTransfer
