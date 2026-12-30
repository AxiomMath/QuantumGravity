import QG.Scalar.Integration.Emission.RegisteredPhysicalPolygonRead
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPackedMate
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedCoefficientSynthesis

/-! The registered stationary opening table and its packed occupied reads
share a single physical polygon chart at every live key. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH
open ScalarModel.BH.IdleLaw (Shape41 mate)
open ScalarModel.Null
open QG.Canonical.BH.IdleLaw
open QG.Scalar.Microscopic.PhysicalStationaryOpening (Family)
open QG.Scalar.Microscopic.PhysicalOpeningFrames (frameHaar_uniform)
open QG.Scalar.Microscopic.PhysicalPolygonRead (Coefficients Insertion)
open QG.Scalar.Microscopic.PhysicalPolygonResidualCoefficients (CoefficientIdentity coefficient_clockFree)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (ClockFree Windows)
open QG.Scalar.Microscopic.PhysicalPolygonEmbeddingAssembly (PackedWave)
open QG.Scalar.Microscopic.PhysicalPolygonPackedMate
open QG.Canonical.PolygonView
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} (A : Family B)

/-- The quantitative spacing of the installed stationary table supplies
the literal canonical separation of the occupied read projections. -/
theorem registeredStationaryPolygon_separate
    (read : ∀ s : Live B, PolygonRead (A.table.atKey s)) :
    Pairwise fun s t => (read s).focus * (read t).focus = 0 := by
  apply QG.Scalar.Microscopic.PhysicalPolygonFocusSeparation.separate read A.readsTT
  intro s t hst
  exact A.charts.separated frameHaar_uniform frameHaar_uniform A.copy
    (s := late A.charts A.floor s) (t := late A.charts A.floor t)
    (fun h => hst (congrArg Subtype.val h))

/-- The actual installed mirror preserves the full shape Lebesgue
measure. This fixes the reflection used in the packed mate insertion. -/
theorem registeredStationaryPolygon_mirror (s : Live B) :
    MeasurePreserving (A.table.atKey s).polygonChart.mirror
      (volume : Measure Shape41) volume := by
  change MeasurePreserving QG.Scalar.Microscopic.PhysicalPolygonMirror.mirror (volume : Measure Shape41) volume
  exact mirror_volume

/-- On the same stationary opening, the read-range equality suffices for
the physical mate inside the original slot, including the residual
coordinate and measured chart factors. -/
theorem registeredStationaryPolygon_slotMate (s : Live B) (D : Insertion (A.table.atKey s))
    (hPacked : PackedWave D)
    (hJ : ∀ odd, AEMeasurable (QG.Scalar.Microscopic.PhysicalPolygonRead.jacobianWeight (A.table.atKey s).polygonChart)
      ((rows (A.table.atKey s).frame.μ odd).restrict ((A.table.atKey s).polygonChart.domain odd)))
    (z : ScalarModel.BH.IdleLaw.Slot) (u v : (D.space z).E)
    (hRead : D.read z v =
      reflectedCoefficient (registeredStationaryPolygon_mirror A s) (D.read z u)) :
    D.slotInsertion z v = mate x (D.slotInsertion z u) :=
  slotInsertion_mate_of_reflected_read D hPacked hJ (registeredStationaryPolygon_mirror A s) z u v hRead

/-- The installed radial keys are the actual square-integrable spectral
basis vectors used to build the opening's packed bins. -/
theorem registeredStationaryPolygon_key_memLp (s : Live B) (i : Fin (A.table.atKey s).packed.n) :
    MemLp ((A.table.atKey s).packed.key i) 2 volume := by
  let u := late A.charts A.floor s
  let l : QG.Scalar.Microscopic.PhysicalShapeDemand.LiveKey B s.val.1 := ⟨s, rfl⟩
  let d := A.charts.dyad s.val.1 u.property
  let K := QG.Scalar.Microscopic.packedRadialKeys s.val (QG.Scalar.Microscopic.PackedRadialBins.reserve_pos (d.margin l))
  change MemLp (⇑(K.vector i)) 2 volume
  exact Lp.memLp (K.vector i)

/-- Synthesize the physical coefficient on the installed stationary
opening and verify its residual clock cut on that same polygon measure. -/
theorem registeredStationaryPolygon_synthesis
    {radius : Radius} {cal : Body.Calibration radius} (s : Live B)
    (G : Feed cal (A.table.atKey s)) (v : x.H.E) (z : ScalarModel.BH.IdleLaw.Slot)
    (hJoint : ∀ a : QG.Canonical.PartnerFrame.Signs,
      MemLp (fun q : Mat3 × Four => fieldContinued G v q.1 a z q.2) 2
        ((A.table.atKey s).frame.μ.prod (volume : Measure Four)))
    (hCut : Windows s.val G.bodies.C) :
    ∃ V : Coefficients (A.table.atKey s), CoefficientIdentity G v z V ∧
      ∀ᵐ q ∂polygonMeasure (A.table.atKey s).frame.μ, ClockFree x s.val (V q) := by
  obtain ⟨V, hV⟩ := QG.Scalar.Microscopic.PhysicalPackedCoefficientSynthesis.exists_coefficient G v z hJoint
    (registeredStationaryPolygon_key_memLp A s)
  exact ⟨V, hV, coefficient_clockFree G hCut hV⟩

/-- Use the stationary openings for both the separated focus projections
and the actual signed placement sum of the registered positive chart. -/
theorem registeredStationaryPolygon_place
    {radius : Radius} {cal : Body.Calibration radius} {Y : Body.Assignment f cal}
    (D : Placement Y A.table) (L : Chart D)
    (source : ∀ s : Live B, Feed cal (A.table.atKey s))
    (polygon : ∀ s : Live B, PhysicalPolygonReadData (A.table.atKey s))
    (hPacked : PhysicalPolygonPackedAction D L source polygon) :
    (Pairwise fun s t => (polygon s).read.focus * (polygon t).read.focus = 0) ∧
      ∀ j v, L.positive j v = v →
        ∃ outputs : Live B → x.H.E, HasSum outputs (D.A j v) ∧ ∀ s,
          places (source s) (polygon s).read ((D.sigma j).P ({s.val} ×ˢ Set.univ) v) (outputs s) :=
  ⟨registeredStationaryPolygon_separate A (fun s => (polygon s).read),
    physicalPolygon_linkAction D L source polygon hPacked⟩

end QG.Scalar.Integration
