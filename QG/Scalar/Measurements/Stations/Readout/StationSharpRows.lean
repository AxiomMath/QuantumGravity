import QG.Scalar.Measurements.Stations.Pulses.StationPulseWriter
import QG.Scalar.Measurements.Stations.Readout.StationRowReaderProgram
import QG.Scalar.Measurements.Stations.Writing.StationProgramWait

/-! The full return lists and the two physical stocks of a single sharp trial. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Recognition QG.Witness QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.ScalarModel.Stations (Record groupAt)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

local notation "Row" => StationRows.Group k A.layout.rows

/-- Write all bands in the same field at the writer's central date. -/
def stationRowWriterAxes {θ : P.box} (W : Writer w S P A E θ L C) : AxisIndex k.Ports → Amp :=
  fun p => (S [(P.z θ.val,2*W.σ+0)]).inverse (dilate L⁻¹ (axis W.T p))

/-- A reader port has a unique row. Its clock, frame and fitted settings
are record-dependent. The propagation uses the actual parameter. -/
def stationRowReaderAxes (D : Reader w S A T) (β : P.box) (r : Record) :
    AxisIndex A.layout.Ports → Amp :=
  fun p =>
    let i : Row := (p.1.2.1,p.1.2.2,p.1.1.1)
    (S [(P.z β.val,D.date r i+0)]).inverse (dilate L⁻¹ (axis (D.frame r i) p))

theorem stationRowReaderAxes_group (D : Reader w S A T) (β : P.box) (r : Record) (i : Row)
    (p : AxisIndex ↥(A.layout.group i)) :
    stationRowReaderAxes D β r (p.1.val,p.2) =
      returnedGroup w S (P.z β.val) L (D.date r i) (D.frame r i) (A.layout.group i) 0 p := by
  have hp := (A.layout.mem_group _ i).mp p.1.property
  have hi : (p.1.val.2.1,p.1.val.2.2,p.1.val.1.1) = i :=
    Prod.ext hp.1 (Prod.ext hp.2.1 hp.2.2)
  simp only [stationRowReaderAxes, hi, returnedGroup]

/-- Equipment, idle and ordinary field in the order of the trial comparison.
The writer uses the member β and the reader uses its one calibrated table
for every mask. The two sets of central returns precede the choice of mask. -/
structure StationSharpRows (D : Reader w S A T) (W : ∀ θ, Writer w S P A E θ L C)
    (β : P.box) (Y : Hilbert) where
  scale : 0 < L
  writer : StationBatteryData (Fin k.s) Unit
  energy : ℝ
  nonneg : 0 ≤ energy
  bound : ∀ M r, r ∈ T.records → ∀ i, stationReferenceReaderGap D W M r i ≤ energy
  stock : Hilbert
  idle : Hilbert
  rest : Hilbert
  left : Hilbert
  right : Hilbert
  X : Split (StationEquipment k.Ports (Key k) (Fin k.s) Unit)
    (StationEquipment A.layout.Ports A.layout.Keys Row (StationReaderSlot T.records)) stock
  U : Split stock idle rest
  R : Split x.H rest Y
  J₀ : Split (stationBatteryApparatus (ι := k.Ports) x writer (stationWriterFlagKey k) scale).H left Y
  J₁ : Split (stationBatteryApparatus (ι := A.layout.Ports) x
    (readerBatteryData T.records energy nonneg (stationReferenceReaderGap D W) bound)
    (stationReaderFlagKey A.layout) scale).H right Y
  field₀ : ∀ a, R.left.pull a = J₀.left.pull
    ((stationBatteryApparatus (ι := k.Ports) x writer (stationWriterFlagKey k) scale).split.left.pull a)
  field₁ : ∀ a, R.left.pull a = J₁.left.pull
    ((stationBatteryApparatus (ι := A.layout.Ports) x
      (readerBatteryData T.records energy nonneg (stationReferenceReaderGap D W) bound)
      (stationReaderFlagKey A.layout) scale).split.left.pull a)
  equip₀ : ∀ a, R.right.pull (U.left.pull (X.left.pull a)) = J₀.left.pull
    ((stationBatteryApparatus (ι := k.Ports) x writer (stationWriterFlagKey k) scale).split.right.pull a)
  equip₁ : ∀ a, R.right.pull (U.left.pull (X.right.pull a)) = J₁.left.pull
    ((stationBatteryApparatus (ι := A.layout.Ports) x
      (readerBatteryData T.records energy nonneg (stationReferenceReaderGap D W) bound)
      (stationReaderFlagKey A.layout) scale).split.right.pull a)
  writerReturn : ∀ j, Return
    (stationBatteryApparatus (ι := k.Ports) x writer (stationWriterFlagKey k) scale)
    (W β).T (groupAt k j none)
    (returnedGroup w S (P.z β.val) L (2*(W β).σ) (W β).T (groupAt k j none))
  readerReturn : ∀ r i, Return
    (stationBatteryApparatus (ι := A.layout.Ports) x
      (readerBatteryData T.records energy nonneg (stationReferenceReaderGap D W) bound)
      (stationReaderFlagKey A.layout) scale)
    (D.frame r i) (A.layout.group i)
    (returnedGroup w S (P.z β.val) L (D.date r i) (D.frame r i) (A.layout.group i))

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

abbrev reader := readerBatteryData T.records B.energy B.nonneg (stationReferenceReaderGap D W) B.bound

abbrev writeLab := stationBatteryApparatus (ι := k.Ports) x B.writer (stationWriterFlagKey k) B.scale

abbrev readLab :=
  stationBatteryApparatus (ι := A.layout.Ports) x B.reader (stationReaderFlagKey A.layout) B.scale

def inputs := stationBareInput x B.X B.U B.R B.writer.nominal B.reader.nominal k.level

def writeExchange (j : Fin k.s) :=
  stationBatteryExchange x B.writer (stationWriterFlagKey k) B.scale (W β).T
    (groupAt k j none) j ⌊C*k.m/k.s⌋₊

def readExchange (r : Record) (i : Row) :=
  stationBatteryExchange x B.reader (stationReaderFlagKey A.layout) B.scale
    (D.frame r i) (A.layout.group i) i ⌊C*k.cols⌋₊

def write (j : Fin k.s) : Unitary Y Y :=
  stationWaitedExchange B.J₀ (B.writerReturn j) (B.writeExchange j).sharp L 0 (2*(W β).σ)

def readSharp (M : Mask) (r : Record) (i : Row) : Unitary B.readLab.H B.readLab.H :=
  stationProgrammedSharp (stationBatteryProgram (B.readExchange r i)
    (stationReaderFlagKey_injective A.layout) (stationReaderExit T.records M r))

def readCut (M : Mask) (r : Record) (i : Row) : Op B.readLab.H :=
  (B.readExchange r i).program (stationReaderExit T.records M r)

def read (M : Mask) (r : Record) (i : Row) : Unitary Y Y :=
  stationWaitedExchange B.J₁ (B.readerReturn r i) (B.readSharp M r i) L T.finish (D.date r i)

def written : Unitary Y Y :=
  (List.ofFn (fun j : Fin k.s => j)).foldl (fun v j => v.trans (B.write j))
    (LinearIsometryEquiv.refl ℂ Y.E)

def before (M : Mask) (r : Record) (hr : r ∈ T.records) (i : Row) : Unitary Y Y :=
  (stationEarlier D M r hr i).foldl (fun v j => v.trans (B.read M r j)) B.written

end StationSharpRows

end QG.Scalar.Measurements.Stations
