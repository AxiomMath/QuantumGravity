import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonChart
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonProductMeasure
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCentredMeasure
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonDyadColours
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPackedNorm
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPackedClock
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRotorHaar

/-! The physical chart and signed live and spent shape families on the
same Haar measure as the opening frames. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.BH (spinFrame uniformFrames)
open QG.ScalarModel.BH.IdleLaw (Shape41 Packed)
open QG.Canonical.PolygonView

namespace QG.Scalar.Microscopic.PhysicalPolygonCarrier

open PhysicalPolygonRows (Windows)

variable {ι : Type*} [Countable ι]
  (P : PhysicalPolygonArmPatches.Allocation ι PhysicalPolygonPoles.positivePatch) (colour : ι)
  {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3}

omit [Countable ι] in
private theorem subPatch : P.positive colour ⊆ PhysicalPolygonMirror.positivePatch :=
  (P.positive_subset colour).trans PhysicalPolygonPoles.positivePatch_subset

/-- The full weighted row push-forward on the actual physical image. -/
theorem measureIdentity (hw : Windows s) (hμ : uniformFrames μ) : PhysicalPolygonChart.MeasureIdentity P colour (s := s) μ PhysicalPolygonCentredMeasure.density := by
  let : IsProbabilityMeasure μ := hμ.1
  intro odd
  have hU := P.positive_open colour
  have hp := subPatch P colour
  apply PhysicalPolygonProductMeasure.coordinates_map hw hU hp P.oddShape_measurable
    PhysicalPolygonCentredMeasure.density_measurable μ odd
  · exact PhysicalPolygonCentredMeasure.image_measurable hU hp
  · have h : μ = PhysicalPolygonCentredMeasure.frameMeasure := partnerUniformFrames_eq_map hμ
    rw [h]
    have hchart := PhysicalPolygonCentredMeasure.chartMeasure_map hU hp
    unfold PhysicalPolygonCentredMeasure.chartMeasure at hchart
    rw [PhysicalPolygonCentredMeasure.baseMeasure_restrict] at hchart
    exact hchart

/-- The exact sixteen-TT-particle chart, including the optional scalar. -/
def chart (hw : Windows s) (hμ : uniformFrames μ) : Chart s μ PhysicalPolygonMirror.shape :=
  PhysicalPolygonChart.chart P colour hw μ PhysicalPolygonCentredMeasure.density
    (fun _ h => PhysicalPolygonCentredMeasure.density_pos (subPatch P colour) h)
    (measureIdentity P colour hw hμ)

/-- Both signed assignments use the chart with its original packed
pulses and full scalar fibre. -/
def shapes (hw : Windows s) (hμ : uniformFrames μ) (p : Packed s) : Shapes (chart P colour hw hμ) p :=
  PhysicalPolygonChart.chartShapes P colour hw μ PhysicalPolygonCentredMeasure.density
    (fun _ h => PhysicalPolygonCentredMeasure.density_pos (subPatch P colour) h)
    (measureIdentity P colour hw hμ) p (PhysicalPolygonDyadColours.packed_pulse_subset p)

/-- The carrier's poles are Borel on every physical row and in fact
fixed once the leg index is given. -/
theorem pole_measurable (hw : Windows s) (hμ : uniformFrames μ) (j : Fin 16) : Measurable (fun a : Row => (chart P colour hw hμ).pole a.shape j) :=
  measurable_const

/-- The physical half-density has a measurable representative for
both laboratory occupation branches. -/
theorem jacobianWeight_aemeasurable (hw : Windows s) (hμ : uniformFrames μ) (odd : Bool) :
    let A := chart P colour hw hμ
    AEMeasurable (PhysicalPolygonRead.jacobianWeight A) ((rows μ odd).restrict (A.domain odd)) := by
  dsimp only
  have h := PhysicalPolygonRowMeasure.energyWeight_measurable hw (P.positive_open colour)
    (subPatch P colour) P.oddShape_measurable PhysicalPolygonCentredMeasure.density_measurable
  refine h.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem ((chart P colour hw hμ).measurableDomain odd)] with a ha
  exact PhysicalPolygonRowMeasure.energyWeight_eq_jacobian hw (subPatch P colour) _ ha

/-- The closed-row arm and scalar-parity mask is Borel on the
original coefficient space. -/
theorem branchSet_measurable (hw : Windows s) (hμ : uniformFrames μ)
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (odd : Bool) :
    MeasurableSet (PhysicalPolygonPackedNorm.branchSet (chart P colour hw hμ) z odd) := by
  have hy : Measurable (fun q : PhysicalPolygonRead.Base => q.2.2.2) :=
    measurable_snd.snd.snd
  exact (hy (P.armAt_preimage_measurable {arm z})).inter
    (hy (P.oddShape_measurable (measurableSet_singleton odd)))

/-- The physical chart and the signed packed waves can be chosen
on every sufficiently large live key using one allocation. -/
theorem eventually_chartShapes {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : QG.ScalarModel.BH.Barrier} {B : QG.Canonical.BH.System w f J F}
    (colourAt : ℕ → ι) (hμ : uniformFrames μ) :
    ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      ∃ (hw : Windows l.val) (p : Packed l.val),
        p.χ = packingTaper ∧
        (p.n : ℝ) ≤ 3 * QG.ScalarModel.BH.r l.val.1 ^ 4 * QG.ScalarModel.BH.IdleLaw.reserve l.val / Real.pi ∧
        (∀ i, MemLp (p.key i) 2 volume) ∧
        (∀ k i, tsupport (p.digit k i) ⊆ P.positive (colourAt l.val.1)) ∧
        Nonempty (Shapes (chart P (colourAt l.val.1) hw hμ) p) := by
  filter_upwards [PhysicalPolygonRows.eventually_windows (B := B),
    eventually_physicalPackedClock (B := B)] with j hj hp l hl
  let q := colourAt l.val.1
  obtain ⟨p, hχ, hn, hkey, hdigit⟩ := hp l hl (P.positive q) (P.positive_open q) (P.positive_nonempty q)
  exact ⟨hj l hl, p, hχ, hn, hkey, hdigit, ⟨shapes P q (hj l hl) hμ p⟩⟩

end QG.Scalar.Microscopic.PhysicalPolygonCarrier
