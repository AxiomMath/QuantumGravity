import QG.Canonical.Native
import QG.Canonical.WriterAdmission
import QG.Canonical.ReaderAdmission

/-! The native writer and reader keep their actual drives, apparatus and grants at the
fixed design through both count limits. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Canonical.NativeStation

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.ScalarModel.Stations (Record)
open QG.Canonical.Stations

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
variable {e : Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
variable {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}
variable {C₅ : Encoder} {E : Code k C₅} {β : P.box}

namespace Writer

abbrev Grant (x : Realized c) := ℕ → ℝ → (K : Hilbert) → State K → Native.Grant x

variable (W : Stations.Writer w S P A E β L C)

abbrev Drive := (i : Native.Index x) → Native.Driven i W.lab W.F 0 (3*L*W.σ)

/-- The fixed input column is tested at every stop of the installed write. -/
def Strong (drive : Drive W) : Prop :=
  ∀ (v : W.lab.H.E) ε, 0 < ε → Native.EventuallyBoth fun i =>
    ∀ t ∈ Set.Icc 0 (3*L*W.σ), ‖(drive i).U t v - W.U t v‖ < ε

/-- Fix the apparatus and its native drives before supplying the encoded
stock. The granted instrument keeps the entire outgoing writer. -/
def OnNetwork (U : Network w S P) (grant : Grant x) : Prop :=
  ∀ᶠ n in atTop, ∀ L h, let A := U.system n L h
    ∀ β : P.box, let W := A.write β
      ∃ (Q : WriterAdmission.FreeCharge W) (drive : Drive W),
        W.price ∧ Strong W drive ∧ ∀ ρ : State (U.k n).Message,
          ∃ equipment : State W.lab.equipment,
            Reduced W.ports ρ equipment ∧
            let req := WriterAdmission.request W Q equipment
            grant n L W.lab.equipment equipment req (fun family =>
              ∀ i B, ((family i).event req.history Set.univ).pull B =
                (QG.Witness.partialExpectation W.lab.split equipment).pull
                  (pullOp ((drive i).U (3*L*W.σ)) B))

end Writer

namespace Reader

abbrev Grant (x : Realized c) := ℕ → ℝ → Fin 5 → Mask → Native.Grant x

variable (D : Stations.Reader w S A T)

abbrev Drive := (i : Native.Index x) → (M : Mask) → (r : ↥T.records) →
  Native.Driven i D.lab (receiveDrive D M r.val) (L*T.finish) (L*P.time)

def OnInput (grant : Mask → Native.Grant x) (Q : ReaderAdmission.FreeCharge D)
    (I : Mask → ReaderAdmission.ReaderInstrument D) (drive : Drive D)
    (β : P.box) (pilot : State x.H) : Prop :=
  ∀ M, ∀ r : ↥T.records, 0 < T.probability pilot r.val → ∃ stock peak,
    ReaderAdmission.Quote D Q M r.val pilot stock peak ∧
    let req := ReaderAdmission.request D Q I β M r.val stock peak
    grant M req (fun family =>
      ∀ i B, ((family i).event req.history Set.univ).pull B =
        D.init (pullOp ((drive i M r).U (L*P.time)) B))

/-- Use a single pair of count floors for the fixed columns at all disks,
all masks and stored records, throughout each receiver's dated interval. -/
def Strong (U : Network w S P) (n : ℕ) (L : ℝ) (h : U.scale n ≤ L)
    (drive : ∀ d, Drive ((U.system n L h).get d)) : Prop :=
  let A := U.system n L h
  ∀ (v : ∀ d, Mask → ↥(A.pilot d).records → (A.get d).lab.H.E) ε, 0 < ε →
    Native.EventuallyBoth fun i => ∀ d M (r : ↥(A.pilot d).records),
      ∀ t ∈ Set.Icc (L*(A.pilot d).finish) (L*P.time),
        ‖(drive d i M r).U t (v d M r) - (A.get d).U M r.val t (v d M r)‖ < ε

/-- The reached writer stock and separately advanced blank use the same
native reader per disk, mask and stored record. Keep the installed quote and
the full output instrument at each reached state. -/
def OnNetwork (U : Network w S P) (grant : Grant x) : Prop :=
  ∀ n L h,
    let A := U.system n L h
    ∃ drive : ∀ d, Drive (A.get d),
      Strong U n L h drive ∧ ∀ d,
        let T := A.pilot d
        let D := A.get d
        ∃ (Q : ReaderAdmission.FreeCharge D) (I : Mask → ReaderAdmission.ReaderInstrument D),
          ReaderAdmission.InstrumentLaw D I ∧ ∀ β : P.box,
            let W := A.write β
            (∀ ρ : State (U.k n).Message, ∃ pilot : State x.H, Reduced (atPilot T W) ρ pilot ∧
              OnInput D (grant n L d) Q I (drive d) β pilot) ∧
            (∃ blank : State x.H, Reduced (waitMap x (L*T.ready)) W.field blank ∧
              OnInput D (grant n L d) Q I (drive d) β blank)

end Reader

end QG.Canonical.NativeStation
