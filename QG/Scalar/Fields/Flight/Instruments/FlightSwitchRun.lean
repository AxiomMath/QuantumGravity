import QG.Scalar.Fields.Flight.Instruments.FlightDataCompare
import QG.Scalar.Fields.Flight.Instruments.FlightReaderCut
import QG.Scalar.Measurements.Stations.Writing.StationSwitchCommand

/-! Exact stopped comparison with the two grouped commands used by
StationOrdinaryWord. All cuts act on the common laboratory split. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null ScalarModel.Shares Witness Boson Recognition QG.Approximation
open Canonical.StationFlags Canonical.Stations QG.Scalar.Measurements.Stations
open ScalarModel.Stations (Record groupAt envelope)

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {w : Field x}
  {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {b l C : ℝ}
  {H : Harmonics} {P : Prior e χ b H} {N : ℕ} {k : Scale N} {A : Slots P k}
  {C₅ : Encoder} {M : Code k C₅} {θ : P.box} {T : PilotPlan w P N l C}
  (a : Shear c) (F : Sectors x.H) (basis : WhiteBasis) (hx : x.θ.boundary = a.boundary F basis)
  {K Y : Hilbert}

def flightWriterRef (W : Writer w S P A M θ l C) (β : P.box) (hl : 0 < l)
    (J : Split W.lab.H K Y) (i : Fin k.s) (s : ℝ) : Op Y :=
  let R := stationDateReturn a F basis hx W.lab S (P.z β.val) hl (2*W.σ)
    W.T (groupAt k i none) s
  stationWaitedCut J R (W.V i) l 0 s

def flightReaderRef (D : Reader w S A T) (β : P.box) (hl : 0 < l)
    (J : Split D.lab.H K Y) (r : Record) (mask : Mask)
    (i : Canonical.StationRows.Group k A.layout.rows) (s : ℝ) : Op Y :=
  let R := stationDateReturn a F basis hx D.lab S (P.z β.val) hl (D.date r i)
    (D.frame r i) (A.layout.group i) s
  stationWaitedCut J R (D.programV mask r i) l T.finish s

theorem flight_writer_evolved (W : Writer w S P A M θ l C)
    (enabled : Fin k.s → Prop) (he : ∀ i, enabled i) :
    Evolved W.lab (fun s => ∑ i, if enabled i then
      envelope c l (2*W.σ) W.σ W.h (1 + W.V i) s else 0) (l*0) (l*(3*W.σ)) W.U := by
  have hEq : (fun s => ∑ i, if enabled i then
      envelope c l (2*W.σ) W.σ W.h (1 + W.V i) s else 0) = W.F := by
    rw [W.program]
    funext s
    simp only [ite_eq_left (he _),stationEnvelope_eq W.length.2.2.1,Finset.smul_sum]
  rw [hEq,mul_zero,show l*(3*W.σ) = 3*l*W.σ by ring]
  exact W.actual

theorem flight_writer_run (W : Writer w S P A M θ l C) (β : P.box) (hl : 0 < l)
    (J : Split W.lab.H K Y) (U : ℝ → Unitary Y Y)
    (hu : StationSolution (fun s => ∑ i, J.left.pull
      (stationWriterCommand a F basis hx W β hl i s)) 0 U)
    {B ε : ℝ} (hp : StationPulseBounds W.h W.σ B) (hε : 0 ≤ ε) (v : Y.E)
    (hDiff : ∀ s ∈ Ioo 0 (3*W.σ), W.h (s-2*W.σ) ≠ 0 → ∀ i,
      let X := flightWriterRef a F basis hx W β hl J i s
      let Z := flightDrivenCut w (lab := W.lab) J (P.z β.val) (W.V i) l 0 s
      ‖Z (U s v) - X (U s v)‖ ≤ ε) :
    ∀ s ∈ Icc 0 (3*W.σ),
      ‖flightDataRun w (P.z β.val) W.lab J l 0 W.U s v - U s v‖ ≤
        (k.s:ℝ) * (B * ε) * 3 := by
  have hPulse := W.length.2.2.1
  have hσ := hPulse.1
  have hab : 0 ≤ 3*W.σ := by positivity
  have he := flight_writer_evolved W (fun _ => True) (fun _ => trivial)
  let R := fun i s => (stationDateReturn a F basis hx W.lab S (P.z β.val) hl (2*W.σ)
    W.T (groupAt k i none) s).identify
  have h := flight_data_compare w (P.z β.val) W.lab J hl hab hPulse (fun _ => 2*W.σ)
    W.V (fun _ => True) W.U he R U hu hp.1 hε v (fun s hs i _ h₀ => hDiff s hs h₀ i)
  intro s hs
  have hB := (abs_nonneg _).trans (hp.1 0)
  apply (h s hs).trans
  rw [Fintype.card_fin,sub_zero]
  refine (mul_le_mul_of_nonneg_left hs.2 (by positivity)).trans_eq ?_
  field_simp

theorem flight_reader_run (D : Reader w S A T) (β : P.box) (hl : 0 < l)
    (J : Split D.lab.H K Y) (r : Record) (hr : r ∈ T.records) (mask : Mask)
    (U : ℝ → Unitary Y Y)
    (hu : StationSolution (fun s => ∑ i, J.left.pull
      (∑ j, stationReaderCommand a F basis hx D β hl r mask (i,j) s)) T.finish U)
    {B ε : ℝ} (hp : ∀ t, |D.h t| ≤ B) (hε : 0 ≤ ε) (v : Y.E)
    (hDiff : ∀ s ∈ Ioo T.finish P.time, ∀ i, rowEnabled T D.date D.allow mask r i →
      D.h (s-D.date r i) ≠ 0 →
      let X := flightReaderRef a F basis hx D β hl J r mask i s
      let Z := flightDrivenCut w (lab := D.lab) J (P.z β.val) (D.programV mask r i) l T.finish s
      ‖Z (U s v) - X (U s v)‖ ≤ ε) :
    ∀ s ∈ Icc T.finish P.time,
      ‖flightDataRun w (P.z β.val) D.lab J l T.finish (D.U mask r) s v - U s v‖ ≤
        (Fintype.card (Canonical.StationRows.Group k A.layout.rows):ℝ) * (B * ε) * P.time := by
  have hSol : StationSolution (fun s => ∑ i, J.left.pull
      (stationReaderCommand a F basis hx D β hl r mask i s)) T.finish U := by
    simpa only [Canonical.StationRows.Group, Fintype.sum_prod_type, map_sum] using hu
  let R := fun i s => (stationDateReturn a F basis hx D.lab S (P.z β.val) hl (D.date r i)
    (D.frame r i) (A.layout.group i) s).identify
  have h := flight_data_compare w (P.z β.val) D.lab J hl T.limits.2.1.le D.pulseLaw
    (D.date r) (D.programV mask r) (rowEnabled T D.date D.allow mask r)
    (D.U mask r) (D.evolve mask r hr) R U hSol hp hε v hDiff
  have hB := (abs_nonneg _).trans (hp 0)
  have ha : 0 ≤ T.finish := (T.limits.1.trans (T.limits.2.2 0 r).1).trans
    ((T.arms 0 r).forward.le.trans (T.limits.2.2 0 r).2.1)
  intro s hs
  exact (h s hs).trans (mul_le_mul_of_nonneg_left
    ((sub_le_self s ha).trans hs.2) (by positivity))

end QG.Scalar.Fields
