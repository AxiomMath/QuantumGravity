import QG.Scalar.Fields.SplitStress.LabSplitFrame
import QG.Scalar.Fields.SplitStress.LabSplitTranslate
import QG.Geometry.Constraints.Weights

/-! The time and spatial axes of the resolved stress probe. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab
open QG.Geometry (testD testD_apply)

set_option autoImplicit false

/-- The time axis is the scalar momentum probe with the inverse volume
factor, and the spatial axes are the frame derivatives of the scalar test. -/
def labSplitAxes (c : Constants) (h : Mat3) (u : Test) (k : Index) : Label :=
  Fin.cases ((0, (-c.hbar / Real.sqrt h.det) • u), 0)
    (fun j => (0, (0, (-c.hbar) • ∑ i : Axis, labSplitFrame h j i • testD i u))) k

/-- The explicit labels realize the defining probes of the resolved split row. -/
theorem labSplitAxes_localY (c : Constants) {h : Mat3} (hh : h.PosDef)
    (u : Test) (k : Index) :
    localY c h (labSplitFrame h) u k (labSplitAxes c h u k) := by
  obtain ⟨hFrame, hMetric⟩ := labSplit_frame hh
  refine ⟨hFrame, hMetric, ?_⟩
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · refine ⟨rfl, rfl, fun r => ?_⟩
    change (((-c.hbar) • ∑ i : Axis, labSplitFrame h j i • testD i u : Test) r) = _
    simp only [smul_apply, sum_apply, smul_eq_mul, testD_apply]

/-- The axes vary continuously in the positive-definite metric and the
Schwartz test in the product topology. -/
theorem labSplitAxes_continuousOn (c : Constants) (k : Index) :
    ContinuousOn (fun p : Mat3 × Test => labSplitAxes c p.1 p.2 k)
      {p : Mat3 × Test | p.1.PosDef} := by
  let D := {p : Mat3 × Test | p.1.PosDef}
  change ContinuousOn _ D
  refine Fin.cases ?_ (fun j => ?_) k
  · have hScalar : ContinuousOn (fun p : Mat3 × Test => -c.hbar / Real.sqrt p.1.det) D :=
      continuousOn_const.div continuous_fst.matrix_det.sqrt.continuousOn
        (fun p hp => (Real.sqrt_pos.mpr (Matrix.PosDef.det_pos hp)).ne')
    exact (continuousOn_const.prodMk (hScalar.smul continuous_snd.continuousOn)).prodMk
      continuousOn_const
  · have hFrame : ContinuousOn (fun p : Mat3 × Test => labSplitFrame p.1) D :=
      labSplitFrame_continuousOn.comp continuous_fst.continuousOn (fun _ hp => hp)
    have hSum : ContinuousOn (fun p : Mat3 × Test =>
        ∑ i : Axis, labSplitFrame p.1 j i • testD i p.2) D := by
      apply continuousOn_finsetSum
      intro i _
      have hEntry : Continuous (fun h : Mat3 => h j i) := continuous_apply_apply j i
      exact (hEntry.comp_continuousOn hFrame).smul
        (((testD i).continuous.comp continuous_snd).continuousOn)
    have hRow := (continuousOn_const (c := -c.hbar)).smul hSum
    exact continuousOn_const.prodMk (continuousOn_const.prodMk hRow)

/-- At each stage, the physical axes are jointly continuous in the metric
and the centre of the spatial probe. -/
theorem labSplitBumpAxes_continuousOn (c : Constants) (R : Smoothing) (n : ℕ) (k : Index) :
    ContinuousOn (fun p : Mat3 × Space3 => labSplitAxes c p.1 (labSplitBump R n p.2) k)
      {p : Mat3 × Space3 | p.1.PosDef} := by
  let D := {p : Mat3 × Space3 | p.1.PosDef}
  let C : Mat3 × Space3 → Mat3 × Test := fun p => (p.1, labSplitBump R n p.2)
  have hC : Continuous C :=
    continuous_fst.prodMk ((labSplitBump_continuous R n).comp continuous_snd)
  have hMap : MapsTo C D {p : Mat3 × Test | p.1.PosDef} := fun _ hp => hp
  change ContinuousOn ((fun p : Mat3 × Test => labSplitAxes c p.1 p.2 k) ∘ C) D
  exact (labSplitAxes_continuousOn c k).comp (f := C) (s := D) hC.continuousOn hMap

end QG.Scalar.Fields
