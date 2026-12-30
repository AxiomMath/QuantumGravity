import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleMeasure
import QG.Scalar.Scattering.Radial.RadialLegMeasure

/-! The a⁵ last-leg zoom in the unit-rest triple and its product with spatial-total volume. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

abbrev SoftRestBase := Space3 × Space3 × Angle

def softRestBaseMeasure : Measure SoftRestBase :=
  (volume : Measure Space3).prod (occupationLegMeasure.prod phaseTwo)

def softRestDomain (a : ℝ) : Set SoftRestBase :=
  {z | a^5 • z.2.1 ∈ AnnularFrame.tripleLastLegDomain}

def softRestChart (a : ℝ) (z : SoftRestBase) : Space3 × Shell 3 :=
  (z.1, AnnularFrame.triplePairCoordinates (a^5 • z.2.1, z.2.2))

theorem softRestDomain_measurable (a : ℝ) : MeasurableSet (softRestDomain a) :=
  AnnularFrame.isOpen_tripleLastLegDomain.measurableSet.preimage
    ((measurable_const_smul (a^5)).comp (measurable_fst.comp measurable_snd))

theorem softRestChart_measurable (a : ℝ) : Measurable (softRestChart a) := by
  have hleg : Measurable (fun z : SoftRestBase => a^5 • z.2.1) :=
    (measurable_const_smul (a^5)).comp (measurable_fst.comp measurable_snd)
  exact measurable_fst.prodMk
    (AnnularFrame.measurable_triplePairCoordinates.comp
      (hleg.prodMk (measurable_snd.comp measurable_snd)))

/-- The scaled last leg and pair-rest angle give the unit-rest triple law on the timelike cut. -/
theorem softRestShape_preserving {a : ℝ} (ha : 0 < a) :
    MeasurePreserving
      (fun z : Space3 × Angle => AnnularFrame.triplePairCoordinates (a^5 • z.1, z.2))
      (ENNReal.ofReal ((a^5)^2) • (occupationLegMeasure.prod phaseTwo).restrict
        (((fun k : Space3 => a^5 • k) ⁻¹' AnnularFrame.tripleLastLegDomain) ×ˢ univ))
      (occupationRestMeasure 1) := by
  have hdilate : MeasurePreserving (fun k : Space3 => a^5 • k)
      (ENNReal.ofReal ((a^5)^2) • occupationLegMeasure) occupationLegMeasure := by
    have hmeas : Measurable (fun k : Space3 => a^5 • k) := measurable_const_smul _
    refine ⟨hmeas, ?_⟩
    apply Measure.ext_of_lintegral
    intro F hF
    rw [lintegral_map hF hmeas, lintegral_smul_measure]
    exact (lintegral_radialLegMeasure_dilate (pow_pos ha 5) hF).symm
  have hcut := hdilate.restrict_preimage AnnularFrame.isOpen_tripleLastLegDomain.measurableSet
  have hshape := AnnularFrame.measurePreserving_triplePairCoordinates.comp
    (hcut.prod (MeasurePreserving.id phaseTwo))
  rw [← Measure.prod_restrict, Measure.restrict_univ]
  change MeasurePreserving (AnnularFrame.triplePairCoordinates ∘
    Prod.map (fun k : Space3 => a^5 • k) (id : Angle → Angle)) _ _
  simpa only [Measure.restrict_smul, Measure.prod_smul_left] using hshape

/-- The spatial total is unchanged, and the last-leg zoom contributes the Jacobian a¹⁰. -/
theorem softRestChart_preserving {a : ℝ} (ha : 0 < a) :
    MeasurePreserving (softRestChart a)
      (ENNReal.ofReal ((a^5)^2) •
        softRestBaseMeasure.restrict (softRestDomain a))
      ((volume : Measure Space3).prod (occupationRestMeasure 1)) := by
  have hdomain : softRestDomain a =
      univ ×ˢ (((fun k : Space3 => a^5 • k) ⁻¹' AnnularFrame.tripleLastLegDomain) ×ˢ univ) := by
    ext z
    simp [softRestDomain]
  rw [softRestBaseMeasure, hdomain, ← Measure.prod_restrict, Measure.restrict_univ]
  change MeasurePreserving (Prod.map (id : Space3 → Space3) (fun z : Space3 × Angle =>
    AnnularFrame.triplePairCoordinates (a^5 • z.1, z.2))) _ _
  simpa only [Measure.prod_smul_right] using
    (MeasurePreserving.id (volume : Measure Space3)).prod (softRestShape_preserving ha)

end QG.Scalar.Scattering
