import QG.Scalar.Measurements.Stations.Writing.StationCopySharp
import QG.Scalar.Measurements.Stations.Writing.StationCopyChange
import QG.Scalar.Measurements.Stations.Pulses.StationPulseProgram
import QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderStep
import QG.Scalar.Measurements.Stations.Writing.StationCountWait

/-! The full and cut rows on the returned field, with the installed battery wait. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Canonical.StationFlags
open private stationProgrammedSharp_commutes_field from
  QG.Scalar.Measurements.Stations.Pulses.StationPredictionReaderStep

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x}
    {ι Key : Type} {lab : Apparatus x} {T : OscFrame w ι}
    {R : Columns lab.equipment (StationNumberLabel ι Key)}
    {I : Finset ι} {key : Key} {F : Unitary lab.H lab.H}
    {g : ℝ → AxisIndex ↥I → Amp} {L : ℝ} {K Y : Hilbert}

def stationWaitedExchange (J : Split lab.H K Y) (D : Return lab T I g)
    (F : Unitary lab.H lab.H) (L a t : ℝ) : Unitary Y Y :=
  let W := stationCopyBattery lab L a t
  stationPrefixIdleLift J ((W.trans (stationPrefixReturned D F)).trans W.symm)

def stationWaitedCut (J : Split lab.H K Y) (D : Return lab T I g)
    (O : Op lab.H) (L a t : ℝ) : Op Y :=
  J.left.pull (pullOp (stationCopyBattery lab L a t) (pullOp D.identify O))

theorem stationWaitedExchange_op (J : Split lab.H K Y) (D : Return lab T I g)
    (F : Unitary lab.H lab.H) (L a t : ℝ) :
    unitaryOp (stationWaitedExchange J D F L a t) = stationWaitedCut J D (unitaryOp F) L a t :=
  stationPrefixIdleLift_op _ _

/-- The two commutations needed for a selected port and the joint cut. -/
structure StationPulseWait (lab : Apparatus x)
    (R : Columns lab.equipment (StationNumberLabel ι Key)) (L : ℝ) : Prop where
  quadrature : ∀ a t m j, Commute (unitaryOp (stationCopyBattery lab L a t))
    (lab.split.right.pull (stationBoundedQuadrature R m j))
  number : ∀ a t m i, Commute (unitaryOp (stationCopyBattery lab L a t))
    (lab.split.right.pull (stationColumnProjection R {b | b.1 i ≤ m}))
  count : ∀ a t (I : Finset ι) cap,
    let A := lab.split.right.pull (stationColumnProjection R {b | (∑ j ∈ I, b.1 j) ≤ cap})
    pullOp (stationCopyBattery lab L a t) A = A

theorem stationPulseWait [Fintype ι] [Fintype Key] {Group Slot : Type}
    [Fintype Group] [Fintype Slot] (x : Realized c) (D : StationBatteryData Group Slot)
    (key : Group → Key) (hL : 0 < L) :
    StationPulseWait (stationBatteryApparatus (ι := ι) x D key hL)
      (stationBatteryColumns x D key hL) L :=
  ⟨fun a t => (stationCountWait x D key hL a t).1,
   fun a t => (stationCountWait x D key hL a t).2,
   fun a t I cap => stationPulseWaitCut x D key hL I cap a t⟩

/-- Both nominal and programmed exchanges retain locality of the full
involution, including the equipment algebra, and the same two cut tails. -/
structure StationPulseRow (T : OscFrame w ι)
    (R : Columns lab.equipment (StationNumberLabel ι Key))
    (I : Finset ι) (key : Key) (F : Unitary lab.H lab.H) (O : Op lab.H) (cap : ℕ) : Prop where
  columns : StationSharpColumns (T := T) (R := R) (I := I) (key := key) F
  onLines : ∀ {g : ℝ → AxisIndex ↥I → Amp} (D : Return lab T I g),
    StationMatrixOn lab.split (g 0) (pullOp D.identify (unitaryOp F))
  cut : ∀ {g : ℝ → AxisIndex ↥I → Amp} (D : Return lab T I g)
      {K Y : Hilbert} (J : Split lab.H K Y) {L : ℝ},
    StationPulseWait lab R L → ∀ a t,
    let V := stationWaitedExchange J D F L a t
    let B := stationWaitedCut J D O L a t
    let P := J.left.pull (lab.split.right.pull
      (stationColumnProjection R {b | (∑ j ∈ I, b.1 j) ≤ cap}))
    (∀ u, V (V u) = u) ∧ ∀ u, ‖B u - V u‖ ≤ ‖P u - u‖ + ‖P (V u) - V u‖

variable {O : Op lab.H} {cap : ℕ}

/-- The return, battery and idle are arbitrary and chosen after the row. -/
theorem stationPulseRow (hF : Sharp lab T R I key F)
    (ha : ∀ a b y u v, let z := lab.split.pair (T.V a u) (R.V (b,y) v)
      O z = if (∑ j ∈ I, a j) ≤ cap ∧ (∑ j ∈ I, b j) ≤ cap then F z else 0)
    (e : lab.equipment.E) (he : ‖e‖ = 1) :
    StationPulseRow (lab := lab) T R I key F O cap := by
  refine ⟨stationSharpColumns_of_sharp hF, fun D =>
    stationCopyUncut D (stationSharp_commutes_field hF) e he, ?_⟩
  intro g D K Y J L hW a t
  have h := stationPulseCut D hF cap O ha _ J (hW.count a t I cap)
  exact ⟨h.1, h.2.2⟩

theorem stationPulseRow_program (hF : Sharp lab T R I key F)
    (ha : ∀ a b y u v, let z := lab.split.pair (T.V a u) (R.V (b,y) v)
      O z = if (∑ j ∈ I, a j) ≤ cap ∧ (∑ j ∈ I, b j) ≤ cap then F z else 0)
    (e : lab.equipment.E) (he : ‖e‖ = 1) {flag : Flag lab R key L}
    {B : Op lab.H} (P : ProgramFlip lab R flag F O B) :
    StationPulseRow (lab := lab) T R I key (stationProgrammedSharp P) B cap := by
  refine ⟨stationSharpColumns_of_program P hF, fun D =>
    stationCopyUncut D (stationProgrammedSharp_commutes_field P hF) e he, ?_⟩
  intro g D K Y J L' hW a t
  have h := stationPulseProgram D hF cap ha P _ J (hW.count a t I cap)
  exact ⟨h.1, h.2.2⟩

end QG.Scalar.Measurements.Stations
