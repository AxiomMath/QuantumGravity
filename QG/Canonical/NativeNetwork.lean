import QG.Canonical.NativePilot
import QG.Canonical.NativeStation

/-! Network conditions for Theorem 16(iii). Complete count removal for the fixed network.
-/

noncomputable section

open Filter
open scoped Classical

namespace QG.Canonical.NativeNetwork

open ScalarModel ScalarModel.Shares ScalarModel.Null Canonical.Stations
open ScalarModel.Stations (Record)

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
variable {e : Background x} {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}
variable {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}
variable {C₅ : Encoder} {E : Code k C₅} {β : P.box}

/-- The final reading uses the installed record blocks and equipment
port on every retained record. The pilot pulls are unnormalized. -/
def finalRead (D : Reader w S A T) (pilot : Record → Pull x.H x.H)
    (read : ↥T.records → Unitary D.lab.H D.lab.H) : Pull x.H D.output :=
  fun B => ∑ r : ↥T.records, pilot r.val
    (D.init (pullOp (read r) (D.lab.split.right.pull (D.blockRead B r))))

theorem finalRead_actual (D : Reader w S A T) (M : Mask) :
    finalRead D (fun r => oneKraus (T.outcome r)) (fun r => D.U M r.val (L*P.time)) =
      (D.collect M).pull := by
  funext B
  exact (D.read M B).symm

def nativeCollect (D : Reader w S A T) (J : NativePilot.Instruments x) (drive : NativeStation.Reader.Drive D)
    (κ : Native.Index x) (M : Mask) : Pull x.H D.output :=
  finalRead D (NativePilot.completePull T J κ) (fun r => (drive κ M r).U (L*P.time))

def nativeAtPilot (T : PilotPlan w P N L C) (W : Writer w S P A E β L C)
    (drive : NativeStation.Writer.Drive W) (κ : Native.Index x) : Pull k.Message x.H :=
  W.start ∘ pullOp ((drive κ).U (3*L*W.σ)) ∘ W.lab.split.left.pull ∘
    pullOp (κ.wait (L*(T.ready-3*W.σ)))

def nativeReceived (D : Reader w S A T) (W : Writer w S P A E β L C)
    (writer : NativeStation.Writer.Drive W) (J : NativePilot.Instruments x)
    (reader : NativeStation.Reader.Drive D) (κ : Native.Index x) (M : Mask) : Pull k.Message D.output :=
  nativeAtPilot T W writer κ ∘ nativeCollect D J reader κ M

def nativeBlank (D : Reader w S A T) (J : NativePilot.Instruments x)
    (reader : NativeStation.Reader.Drive D) (κ : Native.Index x) (M : Mask) : Pull x.H D.output :=
  pullOp (κ.wait (L*T.ready)) ∘ nativeCollect D J reader κ M

def actualBlank (D : Reader w S A T) (M : Mask) : Pull x.H D.output :=
  waitMap x (L*T.ready) ∘ (D.collect M).pull

variable (system : Installation w S P k E L C)

/-- The separate blank is represented by the same freely advanced state
when the pilot and the reader grant their operations. -/
structure Readers where
  drive : ∀ d, NativeStation.Reader.Drive (system.get d)
  charge : ∀ d, ReaderAdmission.FreeCharge (system.get d)
  actual : ∀ d, Mask → ReaderAdmission.ReaderInstrument (system.get d)
  blank : Fin 5 → P.box → State x.H
  blankReduced : ∀ d β, Reduced (waitMap x (L*(system.pilot d).ready)) (system.write β).field (blank d β)

structure Stages where
  writerCharge : ∀ β, WriterAdmission.FreeCharge (system.write β)
  writerDrive : ∀ β, NativeStation.Writer.Drive (system.write β)
  actualPilot : Fin 5 → Fin 6 → PilotAdmission.StageInstrument x
  nativePilot : Fin 5 → NativePilot.Instruments x
  flights : ∀ d, NativePilot.Flights (system.pilot d)
  levels : ∀ d i r, PilotAdmission.PhaseLevels (system.pilot d) i r

variable {system}

def Readers.admits (R : Readers system) (grant : NativeStation.Reader.Grant x) (n : ℕ) : Prop :=
  ∀ d,
    let T := system.pilot d
    let D := system.get d
    ReaderAdmission.InstrumentLaw D (R.actual d) ∧ ∀ β : P.box,
      let W := system.write β
      (∀ ρ : State k.Message, ∃ pilot : State x.H, Reduced (atPilot T W) ρ pilot ∧
        NativeStation.Reader.OnInput D (grant n L d) (R.charge d) (R.actual d) (R.drive d) β pilot) ∧
      NativeStation.Reader.OnInput D (grant n L d) (R.charge d) (R.actual d) (R.drive d) β (R.blank d β)

def Stages.writerAdmits (F : Stages system) (grant : NativeStation.Writer.Grant x) (n : ℕ) : Prop :=
  ∀ β : P.box, let W := system.write β
    W.price ∧ NativeStation.Writer.Strong W (F.writerDrive β) ∧ ∀ ρ : State k.Message,
      ∃ equipment : State W.lab.equipment,
        Reduced W.ports ρ equipment ∧
        let req := WriterAdmission.request W (F.writerCharge β) equipment
        grant n L W.lab.equipment equipment req (fun family =>
          ∀ i B, ((family i).event req.history Set.univ).pull B =
            (QG.Witness.partialExpectation W.lab.split equipment).pull
              (pullOp ((F.writerDrive β i).U (3*L*W.σ)) B))

def Stages.pilotAdmits (F : Stages system) (R : Readers system) (grant : NativePilot.Grant x) (n : ℕ) : Prop :=
  ∀ d, let T := system.pilot d
    PilotAdmission.InstrumentLaw T (F.actualPilot d) ∧
    NativePilot.InstrumentLaw T (F.flights d) (F.nativePilot d) ∧
    NativePilot.WholeLimit T (F.nativePilot d) (F.actualPilot d) ∧
    ∀ β : P.box,
      let W := system.write β
      let base := stateMean W.field x.D.energy
      (∀ input : State k.Message, ∀ ρ, Reduced (atPilot T W) input ρ →
        NativePilot.OnInput T (grant n L d) (F.actualPilot d) (F.nativePilot d) (F.levels d) β ρ base) ∧
      NativePilot.OnInput T (grant n L d) (F.actualPilot d) (F.nativePilot d) (F.levels d) β (R.blank d β) base

/-- Both count floors are fixed before all disks and masks and before
the choice of joint input or idle in the complete error. -/
def WholeLimit (F : Stages system) (R : Readers system) : Prop :=
  ∀ β : P.box, ∀ ε : ℝ, 0 < ε → Native.EventuallyBoth fun κ => ∀ d M,
    let W := system.write β
    let D := system.get d
    ErrorLE (nativeReceived D W (F.writerDrive β) (F.nativePilot d) (R.drive d) κ M) (received D W M) ε ∧
    ErrorLE (nativeBlank D (F.nativePilot d) (R.drive d) κ M) (actualBlank D M) ε {W.field}

def OnNetwork (U : Network w S P) (writer : NativeStation.Writer.Grant x)
    (pilot : NativePilot.Grant x) (reader : NativeStation.Reader.Grant x) : Prop :=
  ∃ R : ∀ n L h, Readers (U.system n L h),
    (∀ n L h, NativeStation.Reader.Strong U n L h (R n L h).drive ∧ (R n L h).admits reader n) ∧
    ∀ᶠ n in atTop, ∀ L h,
      ∃ F : Stages (U.system n L h), F.writerAdmits writer n ∧ F.pilotAdmits (R n L h) pilot n ∧
        WholeLimit F (R n L h)

variable {U : Network w S P} {writeGrant : NativeStation.Writer.Grant x}
variable {pilotGrant : NativePilot.Grant x} {readGrant : NativeStation.Reader.Grant x}

theorem OnNetwork.writer (h : OnNetwork U writeGrant pilotGrant readGrant) :
    NativeStation.Writer.OnNetwork U writeGrant := by
  obtain ⟨_, _, hs⟩ := h
  filter_upwards [hs] with n hn
  intro L hL
  dsimp only
  intro β
  obtain ⟨F, hf, _, _⟩ := hn L hL
  exact ⟨F.writerCharge β, F.writerDrive β, hf β⟩

theorem OnNetwork.pilot (h : OnNetwork U writeGrant pilotGrant readGrant) : NativePilot.OnNetwork U pilotGrant := by
  obtain ⟨R, _, hs⟩ := h
  filter_upwards [hs] with n hn
  intro L hL d
  obtain ⟨F, _, hp, _⟩ := hn L hL
  obtain ⟨ha, hJ, hl, hinputs⟩ := hp d
  refine ⟨F.actualPilot d, F.nativePilot d, F.flights d, ha, hJ, hl, F.levels d, fun β => ?_⟩
  exact ⟨(hinputs β).1, (R n L hL).blank d β, (R n L hL).blankReduced d β, (hinputs β).2⟩

theorem OnNetwork.reader (h : OnNetwork U writeGrant pilotGrant readGrant) :
    NativeStation.Reader.OnNetwork U readGrant := by
  obtain ⟨R, hr, _⟩ := h
  intro n L hL
  let F := R n L hL
  refine ⟨F.drive, (hr n L hL).1, fun d => ?_⟩
  obtain ⟨ha, hinputs⟩ := (hr n L hL).2 d
  refine ⟨F.charge d, F.actual d, ha, fun β => ?_⟩
  exact ⟨(hinputs β).1, F.blank d β, F.blankReduced d β, (hinputs β).2⟩

end QG.Canonical.NativeNetwork
