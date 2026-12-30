import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRows
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPoles
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonArmPatches

/-! Assemble the actual physical polygon read and signed arm patches.
The change-of-variables input is the single combined row push-forward. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Shape41 Packed reserve)
open QG.Canonical.PolygonView
open scoped ENNReal Topology

namespace QG.Scalar.Microscopic.PhysicalPolygonChart

open PhysicalPolygonRows (Windows domain chartScale)
open PhysicalPolygonMirror (pairedPatch mirror isMirror shape)

variable {ι : Type*} [Countable ι]
  (P : PhysicalPolygonArmPatches.Allocation ι PhysicalPolygonPoles.positivePatch) (colour : ι)
  {s : QG.ScalarModel.BH.IdleLaw.Setting} (hw : Windows s) (μ : Measure Mat3)

/-- The measure identity on the fully restricted physical row, with
its own scale and density. It uses the same domain for both inverse
identities, physical fibre and polarization. -/
def MeasureIdentity (density : Shape41 → ℝ) : Prop :=
  ∀ odd,
    Measure.map (coordinates shape (chartScale s (P.positive colour) P.oddShape))
      (((rows μ odd).restrict (domain s (P.positive colour) P.oddShape odd)).withDensity
        (fun a => ENNReal.ofReal (jacobian shape (chartScale s (P.positive colour) P.oddShape) density a))) =
    (momenta odd).restrict
      (coordinates shape (chartScale s (P.positive colour) P.oddShape) ''
        domain s (P.positive colour) P.oddShape odd)

omit [Countable ι] in
private theorem positive_subset : P.positive colour ⊆ PhysicalPolygonMirror.positivePatch :=
  (P.positive_subset colour).trans PhysicalPolygonPoles.positivePatch_subset

/-- The canonical chart on this colour patch. The normalized scalar
wave, poles, read, scale and all labels are the same in every field. -/
def chart (density : Shape41 → ℝ) (hpos : ∀ y ∈ P.patch colour, 0 < density y)
    (hmeasure : MeasureIdentity P colour (s := s) μ density) : Chart s μ shape where
  domain := domain s (P.positive colour) P.oddShape
  measurableDomain := PhysicalPolygonRows.domain_measurable s (P.positive_open colour) P.oddShape_measurable
  scale := chartScale s (P.positive colour) P.oddShape
  density := density
  patch := P.patch colour
  openPatch := P.patch_open colour
  domainPatch := fun _ _ ha => ha.2.2.2.1
  mirror := mirror
  reflection := PhysicalPolygonMirror.mirror_involutive
  mirrorPatch := PhysicalPolygonMirror.mirror_mapsTo (P.positive_axis_pos colour)
  mirrorSmooth := PhysicalPolygonMirror.mirror_smooth (P.positive_axis_pos colour)
  mirrorVolume := PhysicalPolygonMirror.mirror_volume (P.positive_open colour) (P.positive_axis_pos colour)
  mirroredShape := PhysicalPolygonMirror.shape_mirror
  isMirror := isMirror
  timeMate := isMirror
  reflectedSigns := fun y => ⟨PhysicalPolygonMirror.isMirror_mirror y, PhysicalPolygonMirror.isMirror_mirror y⟩
  oddShape := P.oddShape
  reflectedOdd := P.oddShape_mirror
  armAt := P.armAt
  reflected := fun _ _ ha =>
    ⟨PhysicalPolygonRows.domain_reflect (P.positive_axis_pos colour) P.oddShape_mirror ha,
      PhysicalPolygonRows.chartScale_reflect hw (positive_subset P colour) P.oddShape_mirror ha,
      P.armAt_mirror _⟩
  read := fun _ => PhysicalPolygonRows.read
  readDomain := fun odd => (PhysicalPolygonRows.read_inverse hw (positive_subset P colour) odd).1
  leftInverse := fun odd => (PhysicalPolygonRows.read_inverse hw (positive_subset P colour) odd).2.1
  rightInverse := fun odd => (PhysicalPolygonRows.read_inverse hw (positive_subset P colour) odd).2.2
  measurable := fun odd => ⟨PhysicalPolygonRows.image_measurable hw (P.positive_open colour)
      (positive_subset P colour) P.oddShape_measurable odd,
    PhysicalPolygonRows.read_measurable,
    PhysicalPolygonRows.coordinates_measurable hw (P.positive_open colour)
      (positive_subset P colour) P.oddShape_measurable⟩
  regular := fun _ _ ha => PhysicalPolygonRows.regular hw (positive_subset P colour) ha
  changeOfVariables := by
    refine ⟨1 / 2, by norm_num, fun odd => ⟨?_, hmeasure odd⟩⟩
    intro a ha
    refine ⟨hpos a.shape ha.2.2.2.1, ?_⟩
    rw [PhysicalPolygonRows.chartScale_eq ha]
    exact PhysicalPolygonScale.scale_deriv_lower (PhysicalPolygonRows.margins hw (positive_subset P colour) ha)
  scalarWave := PhysicalPolygonScalar.wave s
  scalarProfile := PhysicalPolygonScalar.profile (by unfold r; positivity)
  scalarSupport := fun _ ha => ha.2.2.2.2.2
  pole := PhysicalPolygonPoles.pole
  reflectedPole := PhysicalPolygonPoles.pole_reflected
  transverse := by
    intro odd a ha j
    dsimp only
    rw [PhysicalPolygonRows.chartScale_eq ha]
    exact PhysicalPolygonPoles.transverse (P.patch_subset colour ha.2.2.2.1)
      (PhysicalPolygonRows.margins hw (positive_subset P colour) ha) j

theorem chart_hasCoordinates (density : Shape41 → ℝ) (hpos : ∀ y ∈ P.patch colour, 0 < density y)
    (hmeasure : MeasureIdentity P colour (s := s) μ density) {y : Shape41} (hy : y ∈ P.patch colour)
    {ζ : ℝ} (hζ : ζ ∈ Icc (reserve s / 2) (2 * reserve s)) :
    (chart P colour hw μ density hpos hmeasure).hasCoordinates y ζ := by
  intro p hp g hg
  exact PhysicalPolygonRows.hasScalarFiber hg hp hζ hy

/-- The signed live and spent packets use each exact chart fibre. -/
def chartShapes (density : Shape41 → ℝ) (hpos : ∀ y ∈ P.patch colour, 0 < density y)
    (hmeasure : MeasureIdentity P colour (s := s) μ density) (p : Packed s)
    (hpulse : ∀ j, tsupport (p.pulse j) ⊆ Icc (reserve s / 2) (2 * reserve s)) :
    Shapes (chart P colour hw μ density hpos hmeasure) p := by
  let A := chart P colour hw μ density hpos hmeasure
  apply QG.Scalar.Microscopic.PackedShapeDigits.shapes A
  apply P.physicalPatches colour A p rfl rfl rfl rfl rfl _ hpulse
  intro y hy ζ hζ
  exact chart_hasCoordinates P colour hw μ density hpos hmeasure (Or.inl hy) hζ

end QG.Scalar.Microscopic.PhysicalPolygonChart
