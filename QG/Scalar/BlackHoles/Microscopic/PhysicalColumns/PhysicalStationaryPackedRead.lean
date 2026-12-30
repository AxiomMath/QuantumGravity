import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryPackedInsertion
import QG.Scalar.Integration.Emission.RegisteredPolygonEmbedding

/-! The canonical packed read of the original stationary insertion. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (Feed Live)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalStationaryPackedRead

open PhysicalStationaryOpening (Family)
open PhysicalStationarySlotRows (slotRows mask_mem_slotRows slotRows_fibre slotRows_clockFree slotRows_orthogonal
  reflect_mem_slotRows)
open PhysicalStationaryPackedInsertion (SameArmGram insertion insertion_slot coefficient_mem_range)
open PhysicalPolygonOccupationScreen (Admitted hTag screen)
open PhysicalPolygonSlotGram (SlotProfile slotProfile)
open PhysicalPolygonEmbeddingAssembly (PackedWave PackedMate SharedArmGram)
open PhysicalStationarySlotIsometry (slotHilbert)
open PhysicalPolygonPackedMate (mirror_volume packedMate_of_reflected_read)
open PhysicalPolygonCoefficientReflection (reflect reflect_eq)
open PhysicalPolygonMate (packedSupport_of_profiles)
open PhysicalPolygonRowClosure (rowClosure rowClosure_minimal rowHilbert rowMaskCLM)
open PhysicalPolygonResidualSupport (Windows)
open QG.Scalar.Integration (PhysicalPolygonReadData registeredStationaryCoefficient)
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open private opening_geometry from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCarrier

set_option autoImplicit false

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b}
  (A : Family B) (key : Live B) (G : Feed p (A.table.atKey key))
  (hw : Windows key.val G.bodies.C) (hGram : SameArmGram A key G)

local notation "O" => A.table.atKey key
local notation "D" => insertion A key G hw hGram
private abbrev occupation := Admitted (A.table.atKey key).polygonChart c

local notation "admitted" => occupation A key

private theorem rows_subset (z : Slot) : rowClosure D z ≤ slotRows A key G z :=
  rowClosure_minimal _ _ _ (Submodule.isClosed_topologicalClosure _)
    (fun u => u.2) (fun S hS _ hU => mask_mem_slotRows A key G z S hS hU)

private def profiles (z : Slot) : SlotProfile D admitted z := by
  obtain ⟨hPole,hSet,hJ⟩ :=
    opening_geometry A.charts A.copy (late A.charts A.floor key) (A.atKey key)
  have hSource (u : (rowHilbert D z).E) := slotRows_fibre A key G z (rows_subset A key G hw hGram z u.2)
  exact slotProfile D admitted (fun odd n _ _ => hTag (O).polygonChart c odd n) hJ hPole z
    (fun odd n u => PhysicalOrderedCarrier.orderedCarrier _ z (hSource u)
      (slotRows_clockFree A key G hw z (rows_subset A key G hw hGram z u.2))
      (A.scalarClockBand key) hPole (hSet z) odd n (hJ odd))
    hSource (hSet z)

private theorem installed_sharedGram : SharedArmGram D := by
  intro z z' hn ha S T hS hT u v
  let u' := ((D).read z) u
  let v' := ((D).read z') v
  change ⟪rowMaskCLM hS u', rowMaskCLM hT v'⟫_ℂ = 0
  have hu : u' ∈ slotRows A key G z := u.2
  have hv : v' ∈ slotRows A key G z' := v.2
  exact Submodule.inner_right_of_mem_orthogonal (mask_mem_slotRows A key G z S hS hu)
    (slotRows_orthogonal A key G (hGram z z' hn ha) (mask_mem_slotRows A key G z' T hT hv))

private theorem packedWave : PackedWave D := by
  obtain ⟨_,_,hJ⟩ :=
    opening_geometry A.charts A.copy (late A.charts A.floor key) (A.atKey key)
  apply PhysicalPolygonResidualCoefficients.packedWave_of_sectors D admitted
    (profiles A key G hw hGram) hJ (screen (A.readsTT key) (A.scalarClockBand key))
  intro z N u
  have hPut := insertion_slot A key G hw hGram z u
  exact (Filter.EventuallyEq.of_eq (congrArg (x.F.wave N) hPut)).trans
    (PhysicalStationarySlotIsometry.put_wave A key G hw z u N)

/-- The actual signed coefficient closure supplies the canonical mate
comparison on the whole packed Hilbert sum. -/
theorem packedMate : PackedMate D := by
  obtain ⟨_,_,hJ⟩ :=
    opening_geometry A.charts A.copy (late A.charts A.floor key) (A.atKey key)
  apply packedMate_of_reflected_read D (packedWave A key G hw hGram) hJ
    (packedSupport_of_profiles D (profiles A key G hw hGram)) mirror_volume
  intro z u
  have hu : (D).read z u ∈ slotRows A key G z := u.2
  let v : (slotHilbert A key G z).E :=
    ⟨reflect (P := O) mirror_volume ((D).read z u), reflect_mem_slotRows A key G z hu⟩
  exact ⟨v, reflect_eq mirror_volume ((D).read z u)⟩

/-- The actual canonical read with the simultaneous packed column,
charge mask, ordered reconstruction and physical mate laws. -/
def readData : PhysicalPolygonReadData O := by
  obtain ⟨hPole,_,hJ⟩ :=
    opening_geometry A.charts A.copy (late A.charts A.floor key) (A.atKey key)
  exact PhysicalPolygonReadData.ofInstalledEmbedding (P := O) admitted D (profiles A key G hw hGram) hJ
    (screen (A.readsTT key) (A.scalarClockBand key)) (fun odd n _ _ => hTag (O).polygonChart c odd n)
    hPole (installed_sharedGram A key G hw hGram) (packedWave A key G hw hGram) (packedMate A key G hw hGram)

def readData_profiles (z : Slot) :
    SlotProfile (readData A key G hw hGram).insertion admitted z :=
  profiles A key G hw hGram z

theorem readData_coefficient_mem_range (z : Slot) (v : x.H.E) :
    registeredStationaryCoefficient A key G z v ∈
      range ((readData A key G hw hGram).insertion.read z) :=
  coefficient_mem_range A key G hw hGram z v

end QG.Scalar.Microscopic.PhysicalStationaryPackedRead
