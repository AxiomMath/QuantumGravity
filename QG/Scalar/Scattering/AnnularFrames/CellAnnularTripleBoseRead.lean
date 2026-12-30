import QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleBoseBody

/-! The almost-everywhere evaluation of the physical body-frame chart. -/

noncomputable section
open Filter Function MeasureTheory Set

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Boson

local instance : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤

open private ae_pullbackScreened from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleScreenLp
open private measurePreserving_label_fst from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleBoseLp
open private ae_triplePhysicalToLabel from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleBosePhysical
open private boseBodySortedEquiv boseBodyToChart ae_boseBodyToChart
  from QG.Scalar.Scattering.AnnularFrames.CellAnnularTripleBoseBody

private theorem ae_boseBodySortedEquiv (b : Bool) (f : TripleBoseBodyLp b) :
    ⇑(boseBodySortedEquiv b f).val =ᵐ[tripleSortedBoseMeasure b]
      fun q => tripleSpinRotate (sortedTriplePieceChart b q).1 (f.val (sortedTriplePieceChart b q)) := by
  let e := sortedTriplePieceChart b
  let h := sortedTripleBoseChart_measurePreserving b
  have a := ae_pullbackScreened e h (fun z => tripleChartMomentum b z.1 z.2) (boseBodyToChart b f)
  exact a.trans (h.quasiMeasurePreserving.ae (ae_boseBodyToChart b f))

/-- Evaluation on the physical chart is the body screen rotated by the
proper triad and then relabelled by the actual ordering of all three legs. -/
theorem ae_triplePhysicalBodyEquiv (b : Bool) (f : TripleBoseBodyLp b) :
    ∀ᵐ z ∂tripleLabelProduct b,
      (triplePhysicalBodyEquiv b f).val (sortedTripleLabelChart b z) =
        tripleSpinRelabel z.2
          (tripleSpinRotate (sortedTriplePieceChart b z.1).1 (f.val (sortedTriplePieceChart b z.1))) := by
  let g := boseBodySortedEquiv b f
  let k := triplePhysicalBodyEquiv b f
  let e := triplePhysicalBoseLabelEquiv b
  have he : e k = tripleBoseLabelEquiv b g := e.apply_symm_apply _
  have hk := ae_triplePhysicalToLabel b k.val
  change ⇑(e k).val =ᵐ[tripleLabelProduct b] k.val ∘ sortedTripleLabelChart b at hk
  rw [he] at hk
  filter_upwards [hk, ae_tripleBoseLabelEquiv b g,
    (measurePreserving_label_fst b).quasiMeasurePreserving.ae (ae_boseBodySortedEquiv b f)]
    with z hk hg hv
  exact hk.symm.trans (hg.trans (congrArg (tripleSpinRelabel z.2) hv))

end QG.Scalar.Scattering.AnnularFrame
