import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleBoseLp
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationChart
import QG.Scalar.Scattering.Shifts.HardShiftMeasurable

/-! The physical orientation, length and label measure at a prescribed active total. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.LogMass QG.Scalar.Binding
open private measurable_shiftBoost measurable_shiftMass measurable_shiftTotal
  from QG.Scalar.Scattering.Shifts.HardShiftMeasurable

private abbrev TripleLabels := Equiv.Perm (Fin 3)
scoped instance orderedTripleLabelsMeasurableSpace : MeasurableSpace TripleLabels := ⊤
scoped instance orderedTripleLabelsMeasurableSingletonClass : MeasurableSingletonClass TripleLabels :=
  ⟨fun _ => trivial⟩
local instance : IsFiniteMeasure tripleLabelMeasure :=
  ⟨tripleLabelMeasure_univ.trans_lt (by norm_num)⟩
local instance (b : Bool) : IsFiniteMeasure (sortedTriplePieceLengthMeasure b) :=
  ⟨(sortedTriplePieceLengthMeasure_univ b).trans_lt (measure_lt_top _ _)⟩

abbrev OrderedTripleCoordinates (b : Bool) :=
  (VacancySO3 × sortedTriplePieceLengths b) × TripleLabels

/-- Haar orientation, the exact sorted length marginal, and the six ordered labels. -/
def orderedTripleMeasure (b : Bool) : Measure (OrderedTripleCoordinates b) :=
  (tripleCoefficientMeasure b).prod tripleLabelMeasure

instance (b : Bool) : IsFiniteMeasure (orderedTripleMeasure b) := by
  unfold orderedTripleMeasure tripleCoefficientMeasure
  infer_instance

/-- Reconstruct the unit-rest triple in its ordered slots. -/
def orderedTripleChart (b : Bool) : OrderedTripleCoordinates b ≃ᵐ tripleLabelledPiece b :=
  ((sortedTriplePieceChart b).symm.prodCongr (MeasurableEquiv.refl TripleLabels)).trans
    (sortedTripleLabelChart b)

theorem orderedTripleChart_measurePreserving (b : Bool) :
    MeasurePreserving (orderedTripleChart b) (orderedTripleMeasure b)
      (Measure.comap (Subtype.val : tripleLabelledPiece b → Shell 3) (occupationRestMeasure 1)) :=
  (sortedTripleLabelChart_measurePreserving b).comp
    ((MeasurePreserving.symm (sortedTriplePieceChart b) (sortedTriplePieceChart_measurePreserving b)).prod
      (MeasurePreserving.id tripleLabelMeasure))

private theorem orderedTripleChart_total (b : Bool) (z : OrderedTripleCoordinates b) :
    total (orderedTripleChart b z).val = (1, 0) := by
  let q := (sortedTriplePieceChart b).symm z.1
  change total (labelSortedTriple b (q, z.2)) = (1, 0)
  rw [labelSortedTriple, total_perm]
  exact (sortedTriplePiece_subset b q.property).2

/-- Reconstruct the ordered active legs at the supplied physical total. -/
def orderedTripleAt (b : Bool) (Q : Four) (z : OrderedTripleCoordinates b) : Shell 3 :=
  shellAt (orderedTripleChart b z).val (invariantMass Q) Q

theorem total_orderedTripleAt (b : Bool) {Q : Four} (hQ : Q ∈ futureCone)
    (z : OrderedTripleCoordinates b) : total (orderedTripleAt b Q z) = Q :=
  total_shellAt _ (orderedTripleChart_total b z) Q hQ

theorem restShape_orderedTripleAt (b : Bool) {Q : Four} (hQ : Q ∈ futureCone)
    (z : OrderedTripleCoordinates b) : restShape (orderedTripleAt b Q z) = (orderedTripleChart b z).val :=
  restShape_shellAt _ (orderedTripleChart_total b z) Q hQ

theorem measurable_orderedTripleAt (b : Bool) :
    Measurable (fun z : Four × OrderedTripleCoordinates b => orderedTripleAt b z.1 z.2) := by
  refine Measurable.of_eval fun i => ?_
  have hq : Measurable (fun z : Four × OrderedTripleCoordinates b =>
      (orderedTripleChart b z.2).val i) :=
    (measurable_pi_apply i).comp (measurable_subtype_coe.comp
      ((orderedTripleChart b).measurable.comp measurable_snd))
  have hnull : Measurable nullVec := measurable_id.norm.prodMk measurable_id
  have hm : Measurable (fun z : Four × OrderedTripleCoordinates b => invariantMass z.1) :=
    measurable_shiftMass.comp measurable_fst
  exact (measurable_shiftBoost.comp (measurable_fst.prodMk (hm.smul (hnull.comp hq)))).snd

private theorem measurable_tripleRestShape : Measurable (restShape (n := 3)) := by
  refine Measurable.of_eval fun i => ?_
  have hT : Measurable (total (n := 3)) := measurable_shiftTotal
  have hnull : Measurable nullVec := measurable_id.norm.prodMk measurable_id
  have hrest := measurable_shiftBoost.comp
    ((hT.fst.prodMk hT.snd.neg).prodMk (hnull.comp (measurable_pi_apply i)))
  exact (measurable_shiftMass.comp hT).inv.smul hrest.snd

/-- The cut in the active physical shell, selected in its own unit-rest coordinates. -/
def orderedTriplePhysicalCut (b : Bool) : Set (Shell 3) :=
  restShape ⁻¹' tripleLabelledPiece b

theorem measurableSet_orderedTriplePhysicalCut (b : Bool) :
    MeasurableSet (orderedTriplePhysicalCut b) :=
  (measurableSet_tripleLabelledPiece b).preimage measurable_tripleRestShape

/-- At a timelike residual total, the only additional measure factor in the
ordered triple chart is the exact active mass-squared coarea weight. -/
theorem orderedTripleAt_measurePreserving (b : Bool) (Q : Four) (hQ : Q ∈ futureCone) :
    MeasurePreserving (orderedTripleAt b Q) (restFibreWeight 1 Q • orderedTripleMeasure b)
      ((occupationFibreMeasure 1 Q).restrict (orderedTriplePhysicalCut b)) := by
  let e := fixedTotalShellEquiv 1 Q hQ
  let S := orderedTriplePhysicalCut b
  let μ := occupationRestMeasure 1
  have hpre : e ⁻¹' S =ᵐ[μ] tripleLabelledPiece b := by
    filter_upwards [ae_occupationRestMeasure_total 1] with q hq
    change (restShape (e q) ∈ tripleLabelledPiece b) = (q ∈ tripleLabelledPiece b)
    rw [show e q = shellAt q (invariantMass Q) Q from fixedTotalShellEquiv_apply 1 Q hQ q,
      restShape_shellAt q hq Q hQ]
  have hchart := orderedTripleChart_measurePreserving b
  have hS := measurableSet_tripleLabelledPiece b
  have hval : MeasurePreserving (Subtype.val : tripleLabelledPiece b → Shell 3)
      (Measure.comap Subtype.val μ) (μ.restrict (tripleLabelledPiece b)) :=
    ⟨measurable_subtype_coe, by rw [(MeasurableEmbedding.subtype_coe hS).map_comap, Subtype.range_coe]⟩
  have hmeasure : MeasurePreserving e (restFibreWeight 1 Q • μ) (occupationFibreMeasure 1 Q) :=
    measurePreserving_fixedTotalShellEquiv 1 Q hQ
  have he := hmeasure.restrict_preimage (measurableSet_orderedTriplePhysicalCut b)
  have he' : MeasurePreserving e (restFibreWeight 1 Q • μ.restrict (tripleLabelledPiece b))
      ((occupationFibreMeasure 1 Q).restrict S) := by
    rw [← Measure.restrict_congr_set hpre]
    simpa only [Measure.restrict_smul] using he
  have h := he'.comp ((hval.comp hchart).smul_measure (restFibreWeight 1 Q))
  convert h using 1
  funext z
  exact (fixedTotalShellEquiv_apply 1 Q hQ (orderedTripleChart b z).val).symm

end QG.Scalar.Scattering.AnnularFrame
