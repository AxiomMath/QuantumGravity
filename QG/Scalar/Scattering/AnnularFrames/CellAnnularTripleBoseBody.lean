import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleBosePhysical

/-! Body-screen coordinates on the full physical Bose cuts. -/

noncomputable section
open Filter Function MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson QG.Scalar.Binding

open private rotateScreenedTripleWave ae_tripleSpinRotateClass tripleChartMomentum_rotate_toBody
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleScreenLp

/-- Haar times the lengths measure of all six label copies. -/
def tripleBoseCoefficientMeasure (b : Bool) : Measure (VacancySO3 × sortedTriplePieceLengths b) :=
  (tripleLabelMeasure univ) • tripleCoefficientMeasure b

abbrev TripleBoseBodyLp (b : Bool) :=
  screenedTripleWave (tripleBoseCoefficientMeasure b) (tripleBodyMomentum b ∘ Prod.snd)

private abbrev BoseChartLp (b : Bool) :=
  screenedTripleWave (tripleBoseCoefficientMeasure b) (fun z => tripleChartMomentum b z.1 z.2)

private def boseBodyToChart (b : Bool) : TripleBoseBodyLp b →ₗᵢ[ℂ] BoseChartLp b :=
  rotateScreenedTripleWave (μ := tripleBoseCoefficientMeasure b)
    (p := tripleBodyMomentum b ∘ Prod.snd) (q := fun z => tripleChartMomentum b z.1 z.2)
    Prod.fst measurable_fst (ae_of_all _ fun z => tripleBodyMomentum_nonzero b z.2)
    (ae_of_all _ fun z => (tripleChartMomentum_body b z.1 z.2).symm)

private def boseChartToBody (b : Bool) : BoseChartLp b →ₗᵢ[ℂ] TripleBoseBodyLp b :=
  rotateScreenedTripleWave (μ := tripleBoseCoefficientMeasure b)
    (p := fun z => tripleChartMomentum b z.1 z.2) (q := tripleBodyMomentum b ∘ Prod.snd)
    (fun z => z.1⁻¹) measurable_fst.inv (ae_of_all _ fun z => tripleChartMomentum_nonzero b z.1 z.2)
    (ae_of_all _ fun z => tripleChartMomentum_rotate_toBody b z.1 z.2)

private theorem ae_boseBodyToChart (b : Bool) (f : TripleBoseBodyLp b) :
    ⇑(boseBodyToChart b f).val =ᵐ[tripleBoseCoefficientMeasure b]
      fun z => tripleSpinRotate z.1 (f.val z) :=
  ae_tripleSpinRotateClass (μ := tripleBoseCoefficientMeasure b)
    (p := tripleBodyMomentum b ∘ Prod.snd) (q := fun z => tripleChartMomentum b z.1 z.2)
    Prod.fst measurable_fst (ae_of_all _ fun z => tripleBodyMomentum_nonzero b z.2)
    (ae_of_all _ fun z => (tripleChartMomentum_body b z.1 z.2).symm) f

private theorem ae_boseChartToBody (b : Bool) (f : BoseChartLp b) :
    ⇑(boseChartToBody b f).val =ᵐ[tripleBoseCoefficientMeasure b]
      fun z => tripleSpinRotate z.1⁻¹ (f.val z) :=
  ae_tripleSpinRotateClass (μ := tripleBoseCoefficientMeasure b)
    (p := fun z => tripleChartMomentum b z.1 z.2) (q := tripleBodyMomentum b ∘ Prod.snd)
    (fun z => z.1⁻¹) measurable_fst.inv (ae_of_all _ fun z => tripleChartMomentum_nonzero b z.1 z.2)
    (ae_of_all _ fun z => tripleChartMomentum_rotate_toBody b z.1 z.2) f

private def boseBodyChartEquiv (b : Bool) : TripleBoseBodyLp b ≃ₗᵢ[ℂ] BoseChartLp b := by
  apply LinearIsometryEquiv.ofSurjective (boseBodyToChart b)
  intro f
  refine ⟨boseChartToBody b f, ?_⟩
  apply Subtype.ext
  apply Lp.ext
  have hs : ∀ᵐ z ∂tripleBoseCoefficientMeasure b,
      SpinScreened (tripleChartMomentum b z.1 z.2) (f.val z).ofLp := f.property
  filter_upwards [ae_boseBodyToChart b (boseChartToBody b f), ae_boseChartToBody b f, hs]
    with z h₁ h₂ hs
  rw [h₁, h₂]
  exact tripleSpinRotate_body_chart_inverse b z.1 z.2 hs

theorem sortedTripleBoseChart_measurePreserving (b : Bool) :
    MeasurePreserving (sortedTriplePieceChart b) (tripleSortedBoseMeasure b)
      (tripleBoseCoefficientMeasure b) := by
  let e := sortedTriplePieceChart b
  have he := sortedTriplePieceChart_measurePreserving b
  exact ⟨e.measurable, by
    rw [tripleSortedBoseMeasure, tripleBoseCoefficientMeasure,
      Measure.map_smul _ e.measurable.aemeasurable, he.map_eq]
    rfl⟩

private def boseBodySortedEquiv (b : Bool) : TripleBoseBodyLp b ≃ₗᵢ[ℂ] TripleSortedBoseLp b := by
  let e := sortedTriplePieceChart b
  let p (z : VacancySO3 × sortedTriplePieceLengths b) := tripleChartMomentum b z.1 z.2
  have hp : p ∘ e = (Subtype.val : sortedTriplePiece b → Shell 3) := by
    funext x
    change (e.symm (e x)).val = x.val
    rw [MeasurableEquiv.symm_apply_apply]
  let P := pullbackScreenedTripleWave e (sortedTripleBoseChart_measurePreserving b) p
  let Q : screenedTripleWave (tripleSortedBoseMeasure b) (p ∘ e) ≃ₗᵢ[ℂ] TripleSortedBoseLp b :=
    LinearIsometryEquiv.ofEq _ _ (congrArg (screenedTripleWave (tripleSortedBoseMeasure b)) hp)
  exact (boseBodyChartEquiv b).trans (P.trans Q)

/-- All physical screened Bose waves on either local cut are in the image
of the corresponding body screen. Both sides carry their actual measures. -/
def triplePhysicalBodyEquiv (b : Bool) :
    TripleBoseBodyLp b ≃ₗᵢ[ℂ] triplePhysicalBoseSpace b :=
  (boseBodySortedEquiv b).trans (tripleSortedPhysicalBoseEquiv b)

end QG.Scalar.Scattering.AnnularFrame
