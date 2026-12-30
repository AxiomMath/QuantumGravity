import QG.Scalar.Measurements.Stations.Writing.StationPowerSupply
import QG.Scalar.Measurements.Stations.Readout.ReaderEvolution
import QG.Scalar.Measurements.Stations.Readout.ReaderCollect

/-! One reader stock for all masks, fitted records and chronological cuts. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Canonical
open QG.ScalarModel.Null QG.Canonical.Stations QG.Witness
open QG.ScalarModel.Stations (Record groupAt envelope)
open MeasureTheory

set_option autoImplicit false


section Programme

variable {G : Type} (records : Finset Record) (e₀ : ℝ) (he : 0 ≤ e₀)
  (gap : Mask → Record → G → ℝ) (bound : ∀ M r, r ∈ records → ∀ i, gap M r i ≤ e₀)

abbrev StationReaderSlot (records : Finset Record) := Option (Mask × ↥records)

/-- All true slots and the nominal false slot have the same energy.
The signed fitted gap is subtracted only in the programmed false slot. -/
def readerBatteryData : StationBatteryData G (StationReaderSlot records) where
  nominal _ := none
  level i y s := if y then e₀ else match s with
    | none => e₀
    | some (M,r) => e₀ - gap M r.val i
  nonnegative i y s := by
    split
    · exact he
    cases s with
    | none => exact he
    | some p => exact sub_nonneg.mpr (bound p.1 p.2.val p.2.property i)

def stationReaderExit (M : Mask) (r : Record) : StationReaderSlot records :=
  if hr : r ∈ records then some (M,⟨r,hr⟩) else none

theorem readerBatteryData_gap (M : Mask) (r : Record) (hr : r ∈ records) (i : G) :
    let B := readerBatteryData records e₀ he gap bound
    B.level i true (B.nominal i) - B.level i false (stationReaderExit records M r) = gap M r i := by
  rw [stationReaderExit, dite_eq_left hr]
  exact sub_sub_cancel e₀ _

end Programme

variable {c : Constants} {x : Realized c} {w : Field x}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
  {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
  {C₅ : Encoder} {L C : ℝ}

variable (A : Slots P k) (T : PilotPlan w P N L C) (hL : 0 < L)
  (e₀ : ℝ) (he : 0 ≤ e₀) (gap : Mask → Record → StationRows.Group k A.layout.rows → ℝ)
  (bound : ∀ M r, r ∈ T.records → ∀ i, gap M r i ≤ e₀)

local notation "Group" => StationRows.Group k A.layout.rows
local notation "Battery" => readerBatteryData T.records e₀ he gap bound
local notation "Keys" => stationReaderFlagKey A.layout
local notation "Lab" => stationBatteryApparatus (ι := A.layout.Ports) x Battery Keys hL

set_option maxHeartbeats 1800000 in
/-- Install the group frames on every disk, including the unused rows.
The same initial column and pulse serve all masks and records. -/
def stationReader {σ : ℝ} {h : ℝ → ℝ} (hp : pulse h σ)
    (cell : Fin A.layout.rows → StationPlacement.Cell)
    (date : Record → Group → ℝ) (place : reserved cell date σ T)
    (allow : Record → Group → Bool)
    (frame : Record → Group → OscFrame w A.layout.Ports)
    (sources : RowSources A S T date σ) (ε : ℝ)
    (leaves : ∀ r ∈ T.records, ∀ i, rowLeaves A T cell r i)
    (fits : ∀ r ∈ T.records, ∀ (i : Group) j s,
      let d := P.D (T.estimate r).val
      StationPlacement.fits d d.domain (StationPlacement.hits d (cell i.2.2)) (P.disks i.2.1)
        (C*b/N) (Set.Icc (date r i-σ) (date r i+σ)) (sources r i j s).footprint)
    (corrected : ∀ r ∈ T.records, ∀ i,
      StationSources.corrected (ι := {j // j ∈ A.layout.group i}) b L ε
        (fun j => held S P (T.estimate r) L (date r i) (A.rowSample (T.estimate r) j.1 j.2))
        (fun j => (sources r i j.1 j.2).axis)
        (fun j => if j.2 then (frame r i).p j.1 else (frame r i).q j.1))
    (Q : ∀ r i, StationFlags.Central (w := w) Lab
      (returnedGroup w S (P.z (T.estimate r).val) L (date r i) (frame r i) (A.layout.group i)))
    (R : ∀ r i, StationFlags.Return Lab (frame r i) (A.layout.group i)
      (returnedGroup w S (P.z (T.estimate r).val) L (date r i) (frame r i) (A.layout.group i))) :
    Reader w S A T := by
  let B := Battery
  let lab := Lab
  let hinj := stationReaderFlagKey_injective A.layout
  let ports := stationBatteryColumns (ι := A.layout.Ports) x B Keys hL
  let incoming := stationBatteryIncoming (ι := A.layout.Ports) x B Keys hL
  let z : incoming.idle.E := (1 : ℂ)
  have hz : ‖z‖ = 1 := norm_one
  let stock := stationReady (A := A.layout) incoming z hz
  let supply := blankFresh lab.split stock
  let X := fun r i => stationBatteryExchange x B Keys hL (frame r i)
    (A.layout.group i) i ⌊C*k.cols⌋₊
  let out M r (_ : Group) := stationReaderExit T.records M r
  let program M r i := pullOp
    (stationBatteryTune (ι := A.layout.Ports) x B Keys hL i (out M r i)).symm (X r i).cut
  let retune M r i := stationBatteryProgram (X r i) hinj (out M r i)
  let run := readerEvolution T lab date allow program hL hp
    (fun M r _ i => readerRetune_selfAdjoint (retune M r i) (X r i).cutSelf)
  let terminal := exists_readerCollect T lab stock _ supply run.choose
  let blocks := terminal.choose_spec.choose_spec
  let collect := blocks.choose_spec.2
  exact {
    lab := lab
    ports := ports
    stock := stock
    initial := stationReady_initial (A := A.layout) incoming z hz
    init := (partialExpectation lab.split stock).pull
    supply := supply
    σ := σ
    h := h
    pulseLaw := hp
    cell := cell
    date := date
    place := place
    allow := allow
    frame := frame
    V := fun r i => (X r i).cut
    sources := sources
    approximationError := ε
    setup := fun r hr i =>
      ⟨leaves r hr i, fits r hr i, corrected r hr i, (X r i).readerCut (A := A.layout)⟩
    sharp := fun r i => (X r i).sharp
    sharpAtCentre := fun r _ i => (X r i).sharpSpec
    quadratic := Q
    returned := R
    battery := stationBatteryFlag x B Keys hL hinj
    incomingStock := stationReady_occupied (A := A.layout) incoming z hz
      (stationBatteryBank x B Keys hL hinj B.nominal)
    programV := program
    retune := retune
    flagIncoming := incoming
    flagStock := fun M r => stationBatteryBank x B Keys hL hinj (out M r)
    flagStockStart := ⟨z, hz, stationReady_read (A := A.layout) incoming z hz⟩
    flagExchange := fun M r _ i => stationBatteryBank_exchange (X r i) hinj (out M r)
    flagPreserved := fun M r _ i op hop =>
      ⟨stationBatteryFlag_preserved (X r i) hinj (out M r i) B.nominal op hop,
       stationBatteryFlag_preserved (X r i) hinj (out M r i) (out M r) op hop⟩
    U := run.choose
    evolve := run.choose_spec.1
    output := terminal.choose
    record := terminal.choose_spec.choose
    blockRead := blocks.choose
    blockSpec := blocks.choose_spec.1
    collect := collect.choose
    read := collect.choose_spec }

end QG.Scalar.Measurements.Stations
