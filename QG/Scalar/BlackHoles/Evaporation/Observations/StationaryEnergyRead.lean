import QG.Scalar.BlackHoles.Evaporation.Observations.StationaryDepartedRows
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryPackedRead

/-! Install the enlarged departed rows on the original stationary polygon. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (mate)
open QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (Feed Live polygonMeasure)
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Evaporation.StationaryEnergyRead

open QG.Scalar.Microscopic.PhysicalStationaryOpening (Family)
open QG.Scalar.Microscopic.PhysicalStationaryPackedInsertion (SameArmGram)
open QG.Scalar.Microscopic.PhysicalStationarySlotIsometry (slotHilbert)
open QG.Scalar.Microscopic.PhysicalStationarySlotRows (signedCoefficient)
open QG.Scalar.Microscopic.PhysicalPolygonRead (Coefficients Insertion coefficient_norm_sq)
open QG.Scalar.Microscopic.PhysicalOrderedFocusedRange (Fibre LiteralOrdered literalSector)
open QG.Scalar.Microscopic.PhysicalOrderedSlotRealization (literalColumn literalColumn_wave)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (Windows)
open QG.Scalar.Microscopic.PhysicalPolygonOccupationScreen (Admitted hTag screen)
open QG.Scalar.Microscopic.PhysicalPolygonSlotGram (ColumnData SlotProfile column_inner slotProfile)
open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (rowClosure rowClosure_minimal rowHilbert)
open QG.Scalar.Microscopic.PhysicalPolygonEmbeddingAssembly (PackedWave PackedMate SharedArmGram)
open QG.Scalar.Microscopic.PhysicalPolygonPackedMate (mirror_volume packedMate_of_reflected_read slotInsertion_mate_of_reflected_read)
open QG.Scalar.Microscopic.PhysicalPolygonCoefficientReflection (reflect reflect_eq)
open QG.Scalar.Microscopic.PhysicalPolygonMate (packedSupport_of_profiles)
open QG.Scalar.Microscopic.PhysicalPolygonJointWave (selectedRealized selectedRealized_joint selectedRealized_wave)
open QG.Scalar.Microscopic.PhysicalPolygonPackedNorm (putOfResidual putOfResidual_wave)
open QG.Scalar.Microscopic.PhysicalPolygonBranchSupport (branch_separation)
open QG.Scalar.Microscopic.PhysicalPolygonLinearity (total_add total_smul)
open QG.Scalar.Microscopic.PhysicalPolygonJointWave (polygonCoefficient_aemeasurable)
open QG.Scalar.Integration (PhysicalPolygonReadData registeredStationaryCoefficient)
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open private opening_geometry from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCarrier

set_option autoImplicit false
set_option maxHeartbeats 1200000

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {threshold : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f threshold F}
    {b : Radius} {p : Body.Calibration b} (A : Family B) (key : Live B)
    (G : Feed p (A.table.atKey key))

local notation "O" => A.table.atKey key
local notation "rowsFor" z => stationaryDepartedRows A key G z

private abbrev energyHilbert (z : Slot) : Hilbert := by
  let : IsProbabilityMeasure (O).frame.μ := (O).frame.uniform.1
  let : SigmaFinite (polygonMeasure (O).frame.μ) := by unfold polygonMeasure; infer_instance
  let : MeasurableSpace.CountablyGenerated Mat3 := by
    change MeasurableSpace.CountablyGenerated (Axis → Axis → ℝ)
    infer_instance
  let : IsSeparable (polygonMeasure (O).frame.μ) := isSeparable_of_sigmaFinite _
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology (Coefficients O) := Lp.SecondCountableTopology (E := x.H.E)
  exact
    { E := rowsFor z
      complete := (stationaryDepartedRows_closed A key G z).completeSpace_coe }

private def energyRead (z : Slot) : (energyHilbert A key G z).E →ₗᵢ[ℂ] Coefficients O :=
  (rowsFor z).subtypeₗᵢ

variable (hw : Windows key.val G.bodies.C)

include hw in
private theorem orderedRows (z : Slot) {U : Coefficients O} (hU : U ∈ rowsFor z)
    (odd : Bool) (n : ℕ) : LiteralOrdered z U odd n := by
  obtain ⟨hPole, hSet, hJ⟩ :=
    opening_geometry A.charts A.copy (late A.charts A.floor key) (A.atKey key)
  exact QG.Scalar.Microscopic.PhysicalOrderedCarrier.orderedCarrier U z
    (stationaryDepartedRows_fibre A key G z hU)
    (stationaryDepartedRows_clockFree A key G hw z hU)
    (A.scalarClockBand key) hPole (hSet z) odd n (hJ odd)

private def energyPut (z : Slot) : (energyHilbert A key G z).E →ₗᵢ[ℂ] x.H.E := by
  let : IsProbabilityMeasure (O).frame.μ := (O).frame.uniform.1
  have hGeometry := opening_geometry A.charts A.copy (late A.charts A.floor key) (A.atKey key)
  have hPole := hGeometry.1
  have hSet := hGeometry.2.1
  have hJ := hGeometry.2.2
  let read := energyRead A key G z
  let V (u : (energyHilbert A key G z).E) : QG.Scalar.Microscopic.PhysicalPolygonRead.Base → x.H.E := ⇑(read u)
  let admitted := Admitted (O).polygonChart c
  have hOrdered odd n (u : (energyHilbert A key G z).E) := orderedRows A key G hw z (U := read u) u.2 odd n
  have hRows odd n u σ := polygonCoefficient_aemeasurable (O).polygonChart x z
    (Lp.memLp (read u)) odd (hPole odd) (hSet z odd) n σ
  refine putOfResidual (K := energyHilbert A key G z) (O).polygonChart (selectedRealized x) z V admitted hOrdered hJ hRows
    (branch_separation (O).polygonChart (selectedRealized x) z V (r key.val.1) admitted hOrdered
      (fun odd n _ _ => hTag (O).polygonChart c odd n))
    (fun u => selectedRealized_joint x (Lp.memLp (read u)))
    (fun u => stationaryDepartedRows_fibre A key G z u.2) (hSet z)
    (fun u => Lp.memLp (read u)) ?_ ?_ ?_
  · intro u
    change (∫ q, ‖read u q‖ ^ 2 ∂polygonMeasure (O).frame.μ) = ‖u‖ ^ 2
    rw [← coefficient_norm_sq (read u), LinearIsometry.norm_map]
  · intro N u v
    have he := Lp.coeFn_add (read u) (read v)
    rw [← map_add] at he
    exact total_add (O).polygonChart (selectedRealized x) z V hRows hJ he N
  · intro N a u
    have he := Lp.coeFn_smul a (read u)
    rw [← map_smul] at he
    exact total_smul (O).polygonChart (selectedRealized x) z V hRows hJ he N

private theorem energyPut_wave (z : Slot) (u : (energyHilbert A key G z).E) (N : ℕ) :
    x.F.wave N (energyPut A key G hw z u) =ᵐ[volume] literalSector z (energyRead A key G z u) N := by
  let : IsProbabilityMeasure (O).frame.μ := (O).frame.uniform.1
  refine (selectedRealized_wave x N _).symm.trans ?_
  unfold energyPut
  apply putOfResidual_wave

private theorem columnData (z : Slot) (u : (energyHilbert A key G z).E) :
    ColumnData (Admitted (O).polygonChart c) z (energyRead A key G z u) (energyPut A key G hw z u) := by
  obtain ⟨_, hSet, _⟩ :=
    opening_geometry A.charts A.copy (late A.charts A.floor key) (A.atKey key)
  exact ⟨energyPut_wave A key G hw z u, orderedRows A key G hw z u.2,
    stationaryDepartedRows_fibre A key G z u.2, hSet z,
    ((energyPut A key G hw z).norm_map u).trans ((energyRead A key G z).norm_map u).symm⟩

private theorem energyPut_orthogonal (hGram : SameArmGram A key G) :
    OrthogonalFamily ℂ (fun z : Slot => (energyHilbert A key G z).E) (energyPut A key G hw) := by
  intro z z' hne u v
  obtain ⟨hPole, _, hJ⟩ :=
    opening_geometry A.charts A.copy (late A.charts A.floor key) (A.atKey key)
  rw [column_inner (Admitted (O).polygonChart c)
    (fun odd n _ _ => hTag (O).polygonChart c odd n) hJ hPole
    (columnData A key G hw z u) (columnData A key G hw z' v)]
  by_cases ha : arm z = arm z'
  · exact Submodule.inner_right_of_mem_orthogonal u.2
      (stationaryDepartedRows_sameArm_orthogonal A key G hGram hne ha v.2)
  · refine (L2.inner_def (energyRead A key G z u) (energyRead A key G z' v)).trans ?_
    apply integral_eq_zero_of_ae
    filter_upwards [stationaryDepartedRows_fibre A key G z u.2,
      stationaryDepartedRows_fibre A key G z' v.2] with q hU hV
    change (energyRead A key G z u q ≠ 0 → _) at hU
    change (energyRead A key G z' v q ≠ 0 → _) at hV
    by_cases hu : energyRead A key G z u q = 0
    · simp [hu]
    · have hv : energyRead A key G z' v q = 0 := by
        by_contra hv
        exact ha ((hU hu).1.symm.trans (hV hv).1)
      simp [hv]

variable (hGram : SameArmGram A key G)

private def energyInsertion : Insertion O where
  space := energyHilbert A key G
  put := (energyPut_orthogonal A key G hw hGram).linearIsometry
  read := energyRead A key G

local notation "D" => energyInsertion A key G hw hGram
private abbrev admitted := Admitted (O).polygonChart c

private theorem energyInsertion_slot (z : Slot) (u : (energyHilbert A key G z).E) :
    (D).slotInsertion z u = energyPut A key G hw z u :=
  (energyPut_orthogonal A key G hw hGram).linearIsometry_apply_single u

private theorem energyRows_subset (z : Slot) : rowClosure D z ≤ rowsFor z :=
  rowClosure_minimal _ _ _ (stationaryDepartedRows_closed A key G z)
    (fun u => u.2) (fun _ hS _ hU => rowMask_mem_stationaryDepartedRows A key G z hS hU)

private def energyProfiles (z : Slot) : SlotProfile D (admitted A key) z := by
  obtain ⟨hPole, hSet, hJ⟩ :=
    opening_geometry A.charts A.copy (late A.charts A.floor key) (A.atKey key)
  have hMem (u : (rowHilbert D z).E) := energyRows_subset A key G hw hGram z u.2
  exact slotProfile D (admitted A key) (fun odd n _ _ => hTag (O).polygonChart c odd n) hJ hPole z
    (fun odd n u => orderedRows A key G hw z (hMem u) odd n)
    (fun u => stationaryDepartedRows_fibre A key G z (hMem u)) (hSet z)

include hGram in
private theorem energySharedArmGram : SharedArmGram D := by
  intro z z' hne ha S T hS hT u v
  exact Submodule.inner_right_of_mem_orthogonal
    (rowMask_mem_stationaryDepartedRows A key G z hS u.2)
    (stationaryDepartedRows_sameArm_orthogonal A key G hGram hne ha
      (rowMask_mem_stationaryDepartedRows A key G z' hT v.2))

private theorem energyPackedWave : PackedWave D := by
  obtain ⟨_, _, hJ⟩ :=
    opening_geometry A.charts A.copy (late A.charts A.floor key) (A.atKey key)
  apply QG.Scalar.Microscopic.PhysicalPolygonResidualCoefficients.packedWave_of_sectors D (admitted A key)
    (energyProfiles A key G hw hGram) hJ (screen (A.readsTT key) (A.scalarClockBand key))
  intro z N u
  have he := energyInsertion_slot A key G hw hGram z u
  exact (Filter.EventuallyEq.of_eq (congrArg (x.F.wave N) he)).trans
    (energyPut_wave A key G hw z u N)

private theorem energyPackedMate : PackedMate D := by
  obtain ⟨_, _, hJ⟩ :=
    opening_geometry A.charts A.copy (late A.charts A.floor key) (A.atKey key)
  apply packedMate_of_reflected_read D (energyPackedWave A key G hw hGram) hJ
    (packedSupport_of_profiles D (energyProfiles A key G hw hGram)) mirror_volume
  intro z u
  let v : (energyHilbert A key G z).E :=
    ⟨reflect (P := O) mirror_volume ((D).read z u), reflect_mem_stationaryDepartedRows A key G z u.2⟩
  exact ⟨v, reflect_eq mirror_volume ((D).read z u)⟩

/-- The actual physical polygon read with the joint-cut-closed departed
coefficient ranges on the original stationary polygon. -/
def energyReadData : PhysicalPolygonReadData O := by
  obtain ⟨hPole, _, hJ⟩ :=
    opening_geometry A.charts A.copy (late A.charts A.floor key) (A.atKey key)
  exact PhysicalPolygonReadData.ofInstalledEmbedding (admitted A key) D
    (energyProfiles A key G hw hGram) hJ (screen (A.readsTT key) (A.scalarClockBand key))
    (fun odd n _ _ => hTag (O).polygonChart c odd n) hPole (energySharedArmGram A key G hw hGram)
    (energyPackedWave A key G hw hGram) (energyPackedMate A key G hw hGram)

local notation "K" => energyReadData A key G hw hGram

theorem energyReadData_range (z : Slot) :
    Set.range ((K).insertion.read z) = (rowsFor z : Set (Coefficients O)) := by
  ext U
  constructor
  · rintro ⟨u, rfl⟩
    exact u.2
  · intro hU
    exact ⟨⟨U, hU⟩, rfl⟩

def energyReadData_profiles (z : Slot) :
    SlotProfile (K).insertion (admitted A key) z :=
  energyProfiles A key G hw hGram z

/-- Embed the original packed slots by the same physical coefficient. -/
def originalSlot (z : Slot) (u : (slotHilbert A key G z).E) : ((K).insertion.space z).E :=
  ⟨u.val, slotRows_le_stationaryDepartedRows A key G z u.2⟩

theorem energyReadData_put_originalSlot (z : Slot) (u : (slotHilbert A key G z).E) :
    (K).insertion.slotInsertion z (originalSlot A key G hw hGram z u) =
      (QG.Scalar.Microscopic.PhysicalStationaryPackedInsertion.insertion A key G hw hGram).slotInsertion z u := by
  let U : (energyHilbert A key G z).E := originalSlot A key G hw hGram z u
  have hSame : energyPut A key G hw z U = QG.Scalar.Microscopic.PhysicalStationarySlotIsometry.put A key G hw z u := by
    apply QG.Scalar.Scattering.wave_extensionality x.F
    intro N
    exact (energyPut_wave A key G hw z U N).trans
      (QG.Scalar.Microscopic.PhysicalStationarySlotIsometry.put_wave A key G hw z u N).symm
  exact (energyInsertion_slot A key G hw hGram z U).trans
    (hSame.trans (QG.Scalar.Microscopic.PhysicalStationaryPackedInsertion.insertion_slot A key G hw hGram z u).symm)

def signedSlot (z : Slot) (sign : Bool) (v : x.H.E) : ((K).insertion.space z).E :=
  ⟨signedCoefficient A key G z sign v, signedCoefficient_mem_stationaryDepartedRows A key G z sign v⟩

theorem energyReadData_coefficient_mem_range (z : Slot) (v : x.H.E) :
    registeredStationaryCoefficient A key G z v ∈ Set.range ((K).insertion.read z) :=
  ⟨signedSlot A key G hw hGram z false v, rfl⟩

/-- The positive and negative columns remain the original literal column
and its physical mate. -/
theorem energyReadData_put_signedSlot (z : Slot) (sign : Bool) (v : x.H.E) :
    (K).insertion.slotInsertion z (signedSlot A key G hw hGram z sign v) =
      if sign then mate x (literalColumn A key G v hw z) else literalColumn A key G v hw z := by
  have hPositive : (D).slotInsertion z (signedSlot A key G hw hGram z false v) =
      literalColumn A key G v hw z := by
    let U : (energyHilbert A key G z).E := signedSlot A key G hw hGram z false v
    refine (energyInsertion_slot A key G hw hGram z U).trans ?_
    apply QG.Scalar.Scattering.wave_extensionality x.F
    intro N
    exact (energyPut_wave A key G hw z U N).trans (literalColumn_wave A key G v hw z N).symm
  cases sign
  · exact hPositive
  · change (D).slotInsertion z (signedSlot A key G hw hGram z true v) =
      mate x (literalColumn A key G v hw z)
    obtain ⟨_, _, hJ⟩ :=
      opening_geometry A.charts A.copy (late A.charts A.floor key) (A.atKey key)
    rw [← hPositive]
    apply slotInsertion_mate_of_reflected_read D (energyPackedWave A key G hw hGram) hJ mirror_volume
    exact reflect_eq mirror_volume (registeredStationaryCoefficient A key G z v)

end QG.Scalar.Evaporation.StationaryEnergyRead
