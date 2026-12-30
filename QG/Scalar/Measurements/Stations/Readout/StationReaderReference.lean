import QG.Scalar.Measurements.Stations.Readout.StationReaderEnergy
import QG.Scalar.Measurements.Stations.Readout.StationFrameCorrectReader

/-! Physical reference programme on the same supported and unused frames.
The first battery has zero charge while computing the predicted means. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares QG.Boson Canonical Canonical.Stations Canonical.StationFlags
open QG.Scalar.Geometry
open ScalarModel.Stations (Record groupAt)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 3072

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent} {w : Field x}
  {χ : Test} {b L C : ℝ} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {k : Scale N} {A : Slots P k} {T : PilotPlan w P N L C}
  {C₅ : Encoder} {E : Code k C₅}

open private zero_mem from QG.Scalar.Measurements.Survey.Apparatus.NativePilotTree

variable (A T)
local notation "Row" => StationRows.Group k A.layout.rows

/-- Both the zero-charge and final programme use a physical central
derivative on every group, including the padded branch of the table. -/
def stationReaderReference (a : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = a.boundary sectors basis)
    (hF : QG.Scalar.Integration.PilotBounds F e S)
    (hU : ∀ θ : P.box, Nonempty (StationEquatorFamily (P.D θ.val)))
    (hL : 0 < L)
    {σ : ℝ} {h : ℝ → ℝ} (hp : pulse h σ)
    (cell : Fin A.layout.rows → StationPlacement.Cell)
    (date : Record → Row → ℝ) (place : reserved cell date σ T)
    (ht : ∀ r i, date r i ∈ Ioo 0 P.time)
    (allow : Record → Row → Bool)
    (frame : Record → Row → OscFrame w A.layout.Ports)
    (hPad : ∀ r ∉ T.records, ∀ i, frame r i = frame 0 i)
    (sources : RowSources A S T date σ) (ε : ℝ)
    (leaves : ∀ r ∈ T.records, ∀ i, rowLeaves A T cell r i)
    (fits : ∀ r ∈ T.records, ∀ (i : Row) j s,
      let d := P.D (T.estimate r).val
      StationPlacement.fits d d.domain (StationPlacement.hits d (cell i.2.2)) (P.disks i.2.1)
        (C*b/N) (Icc (date r i-σ) (date r i+σ)) (sources r i j s).footprint)
    (hc : ∀ r ∈ T.records, ∀ i,
      StationSources.corrected (ι := {j // j ∈ A.layout.group i}) b L ε
        (fun j => held S P (T.estimate r) L (date r i) (A.rowSample (T.estimate r) j.1 j.2))
        (fun j => (sources r i j.1 j.2).axis)
        (fun j => if j.2 then (frame r i).p j.1 else (frame r i).q j.1)) :
    Reader w S A T := by
  let gap := fun (_ : Mask) (_ : Record) (_ : Row) => (0 : ℝ)
  have hBound : ∀ M r, r ∈ T.records → ∀ i, gap M r i ≤ 0 := fun _ _ _ _ => le_rfl
  let charge := readerBatteryData T.records 0 le_rfl gap hBound
  let lab := stationBatteryApparatus (ι := A.layout.Ports) x charge (stationReaderFlagKey A.layout) hL
  have hs (r : Record) (i : Row) :
      ∀ j : AxisIndex ↥(A.layout.group i),
        SmoothEnergy (stationColumnEnergy L (frame r i) (j.1.val,j.2)) := by
    have hsup (u : Record) (hu : u ∈ T.records) := stationReaderColumns_regular
      (A := A) (T := T) hF hL u (hU _) date i (Ioo_subset_Icc_self (ht u i))
        (frame u i) sources (hc u hu i)
    by_cases hr : r ∈ T.records
    · exact hsup r hr
    · rw [hPad r hr i]
      exact hsup 0 (zero_mem T)
  exact stationReader A T hL 0 le_rfl gap hBound hp cell date place allow frame sources ε
    leaves fits hc
    (fun r i => Classical.choice (stationGroupCentral_exists (P := P) hF (T.estimate r)
      (ht r i) hL lab (frame r i) (A.layout.group i) (hs r i)))
    (fun r i => Classical.choice (stationReturn_exists a sectors basis hx lab S (P.z (T.estimate r).val)
      hL (date r i) (frame r i) (A.layout.group i)))

end QG.Scalar.Measurements.Stations
