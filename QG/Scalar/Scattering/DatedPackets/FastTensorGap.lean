import QG.Scalar.Scattering.Clustering.FastCubicScale
import QG.Scalar.Scattering.DatedPackets.FastTensorAnnular
import QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairPlane

/-! The physical all-tensor row contracted with a parent screen coordinate.
The quotient keeps its value at zero gap. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.TensorTests Fields

open private tensorScreen_coord_bound from QG.Scalar.Fields.Returns.Gap.RareReturnGapTensorScreen
open private screenCoordinate_positiveScale from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPairPlane
open private rareSplitGap_continuous from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

def fastTensorGap (c : Constants) (a b d : Axis × Axis) (z : Space3 × Space3) : ℂ :=
  (∑ rs : Axis × Axis,
    relativeEntry_wickShell_physicalVertex c (tt a.1 a.2) (tt b.1 b.2) (tt rs.1 rs.2)
      (wickVertexPlane z) * screenCoordinate (tt d.1 d.2) (z.1+z.2) (tt rs.1 rs.2)) /
    (rareSplitGap z : ℂ)

theorem fastTensorGap_measurable (c : Constants) (a b d : Axis × Axis) :
    Measurable (fastTensorGap c a b d) := by
  unfold fastTensorGap
  refine Measurable.div ?_ rareSplitGap_continuous.measurable.complex_ofReal
  have hsum : Measurable (fun z : Space3 × Space3 => z.1 + z.2) := by fun_prop
  refine Finset.measurable_fun_sum _ fun rs _ => Measurable.mul ?_
    ((measurable_screenCoordinate (tt d.1 d.2) (tt rs.1 rs.2)).comp hsum)
  simp_rw [relativeEntry_wickShell_physicalTensor_plane]
  exact measurable_const.mul (rareReturn_tensorTensorScreened_measurable c _ _ _ _)

theorem fastTensorGap_scale (c : Constants) (a b d : Axis × Axis) {s : ℝ}
    (hs : 0 < s) (z : Space3 × Space3) :
    (Real.sqrt s : ℂ) * fastTensorGap c a b d (s • z) = fastTensorGap c a b d z := by
  simp only [fastTensorGap, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun rs _ => ?_
  rw [Prod.smul_fst, Prod.smul_snd, ← smul_add, screenCoordinate_positiveScale _ _ hs]
  rw [mul_div_right_comm, ← mul_assoc, fastCubic_divided_scale c hs, mul_div_right_comm]

theorem fastTensorGap_annular (c : Constants) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ C ≥ (0 : ℝ), ∀ a b d : Axis × Axis, ∀ z : Space3 × Space3,
      ‖z.1‖ ∈ Set.Icc δ R → ‖z.2‖ ∈ Set.Icc δ R → z.1 + z.2 ≠ 0 →
      ‖fastTensorGap c a b d z‖ ≤ C / Real.sqrt ‖z.1 + z.2‖ := by
  obtain ⟨C,hC,h⟩ := fastTensor_annular c hδ hR
  refine ⟨C,hC,fun a b d z ha hb hd => ?_⟩
  exact (h z ha hb hd _ (screenCoordinate_screen (tt d.1 d.2) _)
    (fun i j => tensorScreen_coord_bound d.1 d.2 (tt i j) _)).2 a.1 a.2 b.1 b.2

end QG.Scalar.Scattering
