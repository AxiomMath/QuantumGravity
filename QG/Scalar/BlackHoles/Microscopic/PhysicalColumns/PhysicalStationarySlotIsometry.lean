import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationarySlotRows
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedSlotRealization

/-! The literal isometric Fock insertion of the entire closed
stationary coefficient space of a slot. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.IdleLaw (Feed Live polygonMeasure)
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalStationarySlotIsometry

open PhysicalStationaryOpening (Family)
open PhysicalStationarySlotRows (slotRows slotRows_fibre slotRows_clockFree coefficient_mem_slotRows)
open PhysicalPolygonRead (Coefficients)
open PhysicalOrderedFocusedRange (Fibre LiteralOrdered literalSector)
open PhysicalPolygonResidualSupport (Windows)
open PhysicalOrderedSlotRealization (literalColumn literalColumn_wave)
open QG.Scalar.Integration (registeredStationaryCoefficient)
open private stationaryGeometry literal_exists literal_rows sectionOf
  from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedFocusedRange
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open private opening_geometry from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCarrier
open private fockSections from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding

set_option autoImplicit false

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {b : Radius} {p : Body.Calibration b}
  (A : Family B) (key : Live B) (G : Feed p (A.table.atKey key))

local notation "O" => A.table.atKey key

/-- The actual Hilbert carrier, in the original four-factor product measure. -/
abbrev slotHilbert (z : Slot) : Hilbert := by
  let : IsProbabilityMeasure (O).frame.μ := (O).frame.uniform.1
  let : SigmaFinite (polygonMeasure (O).frame.μ) := by unfold polygonMeasure; infer_instance
  let : MeasurableSpace.CountablyGenerated Mat3 := by
    change MeasurableSpace.CountablyGenerated (Axis → Axis → ℝ)
    infer_instance
  let : IsSeparable (polygonMeasure (O).frame.μ) := isSeparable_of_sigmaFinite _
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  let : SecondCountableTopology (Coefficients O) := Lp.SecondCountableTopology (E := x.H.E)
  exact
    { E := slotRows A key G z
      complete := (Submodule.isClosed_topologicalClosure _).completeSpace_coe }

def read (z : Slot) : (slotHilbert A key G z).E →ₗᵢ[ℂ] Coefficients O :=
  (slotRows A key G z).subtypeₗᵢ

variable (hw : Windows key.val G.bodies.C)

include hw in
theorem slotRows_ordered (z : Slot) (U : (slotHilbert A key G z).E) (odd : Bool) (n : ℕ) :
    LiteralOrdered z (read A key G z U) odd n := by
  obtain ⟨hPole,hSet,hJ⟩ :=
    opening_geometry A.charts A.copy (late A.charts A.floor key) (A.atKey key)
  exact PhysicalOrderedCarrier.orderedCarrier (read A key G z U) z
    (slotRows_fibre A key G z U.2) (slotRows_clockFree A key G hw z U.2)
    (A.scalarClockBand key) hPole (hSet z) odd n (hJ odd)

include hw in
private theorem exists_column (z : Slot) (U : (slotHilbert A key G z).E) :
    ∃ v : x.H.E, (∀ N, x.F.wave N v =ᵐ[volume] literalSector z (read A key G z U) N) ∧
      ‖v‖ ^ 2 = ‖read A key G z U‖ ^ 2 :=
  literal_exists (stationaryGeometry A key) z _ (slotRows_fibre A key G z U.2)
    (slotRows_ordered A key G hw z U)

private def column (z : Slot) (U : (slotHilbert A key G z).E) : x.H.E :=
  (exists_column A key G hw z U).choose

private theorem column_wave (z : Slot) (U : (slotHilbert A key G z).E) (N : ℕ) :
    x.F.wave N (column A key G hw z U) =ᵐ[volume] literalSector z (read A key G z U) N :=
  (exists_column A key G hw z U).choose_spec.1 N

/-- Isometric insertion of the actual closed row coefficient space,
including every original stationary column. -/
def put (z : Slot) : (slotHilbert A key G z).E →ₗᵢ[ℂ] x.H.E where
  toFun := column A key G hw z
  map_add' U V := by
    let : IsProbabilityMeasure (O).frame.μ := (O).frame.uniform.1
    let H := stationaryGeometry A key
    obtain ⟨_,_,hJ⟩ :=
      opening_geometry A.charts A.copy (late A.charts A.floor key) (A.atKey key)
    let R := read A key G z
    apply QG.Scalar.Scattering.wave_extensionality x.F
    intro N
    refine (column_wave A key G hw z (U + V) N).trans ?_
    rw [map_add]
    exact (PhysicalPolygonLinearity.total_add (O).polygonChart
      (PhysicalPolygonJointWave.selectedRealized x) z (sectionOf O) (literal_rows H z)
      hJ (Lp.coeFn_add (R U) (R V)) N).trans
      (((fockSections x).wave_add N _ _).trans
        ((column_wave A key G hw z U N).add (column_wave A key G hw z V N))).symm
  map_smul' a U := by
    let : IsProbabilityMeasure (O).frame.μ := (O).frame.uniform.1
    let H := stationaryGeometry A key
    obtain ⟨_,_,hJ⟩ :=
      opening_geometry A.charts A.copy (late A.charts A.floor key) (A.atKey key)
    let R := read A key G z
    apply QG.Scalar.Scattering.wave_extensionality x.F
    intro N
    refine (column_wave A key G hw z (a • U) N).trans ?_
    rw [map_smul]
    exact (PhysicalPolygonLinearity.total_smul (O).polygonChart
      (PhysicalPolygonJointWave.selectedRealized x) z (sectionOf O) (literal_rows H z)
      hJ (Lp.coeFn_smul a (R U)) N).trans
      (((fockSections x).wave_smul N a _).trans ((column_wave A key G hw z U N).const_smul a)).symm
  norm_map' U := by
    change ‖column A key G hw z U‖ = ‖U‖
    have hn : ‖column A key G hw z U‖ ^ 2 = ‖read A key G z U‖ ^ 2 :=
      (exists_column A key G hw z U).choose_spec.2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (hn.trans (congrArg (fun t : ℝ => t ^ 2) ((read A key G z).norm_map U)))

theorem put_wave (z : Slot) (U : (slotHilbert A key G z).E) (N : ℕ) :
    x.F.wave N (put A key G hw z U) =ᵐ[volume] literalSector z (read A key G z U) N :=
  column_wave A key G hw z U N

def coefficientSlot (z : Slot) (v : x.H.E) : (slotHilbert A key G z).E :=
  ⟨registeredStationaryCoefficient A key G z v, coefficient_mem_slotRows A key G z v⟩

theorem put_coefficientSlot (z : Slot) (v : x.H.E) :
    put A key G hw z (coefficientSlot A key G z v) = literalColumn A key G v hw z := by
  apply QG.Scalar.Scattering.wave_extensionality x.F
  intro N
  exact (put_wave A key G hw z (coefficientSlot A key G z v) N).trans
    (literalColumn_wave A key G v hw z N).symm

end QG.Scalar.Microscopic.PhysicalStationarySlotIsometry
