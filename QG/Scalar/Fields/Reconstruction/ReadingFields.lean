import QG.Scalar.Fields.Reconstruction.ReadingRate
import QG.Scalar.Fields.Reconstruction.RankTests
import QG.Scalar.Geometry.Dirichlet.StationaryEnergy
import QG.Scalar.Geometry.Normalization.WeakSlope
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Continuous point readings of the actual strong stationary fields. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction Matrix.Norms.Elementwise
namespace QG.Scalar.Fields
open ScalarModel Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option synthInstance.maxSize 2048

private def readingInput {c : Constants} (B : StationaryEnergy c) (z : Phase) : FieldInput :=
  (z, B.w z)

def readingBall {c : Constants} (B : StationaryEnergy c) : Set Phase :=
  Metric.ball 0 B.radius

private theorem readingInput_analytic {c : Constants} (B : StationaryEnergy c) {z : Phase}
    (hz : z ∈ readingBall B) : AnalyticAt ℝ (readingInput B) z :=
  analyticAt_id.prod (B.graph_analytic z hz)

private theorem readingInput_continuousOn {c : Constants} (B : StationaryEnergy c) :
    ContinuousOn (readingInput B) (readingBall B) :=
  fun _ hz => (readingInput_analytic B hz).continuousAt.continuousWithinAt

private def fieldBCF (T : FieldInput →L[ℝ] ScalarCompletion 2) : FieldInput →L[ℝ] (Space3 →ᵇ ℝ) :=
  scalarDerivativeBCF [] (by simp) ∘L T

private def spatialReading (j : Axis) : Phase →L[ℝ] (Space3 →ᵇ ℝ) :=
  scalarDerivativeBCF [j] (by simp) ∘L positionInput sc

private theorem fieldBCF_eq (T : FieldInput →L[ℝ] ScalarCompletion 2) (v : FieldInput) (r : Space3) :
    fieldBCF T v r = scalarValue r (T v) := rfl

/-- The metric reading extended to the strong coordinates. Its value on a
smooth physical slice uses the selected stationary auxiliary fields. -/
def strongReadingMetric {c : Constants} (B : StationaryEnergy c) (z : Phase) (r : Space3) : Tensor :=
  let v := fieldValues c (readingInput B z) r
  assemble v.metric (1 + v.lapseCorrection) v.shift

/-- The scalar field as a bounded continuous spatial function on the strong
phase space. -/
def strongReadingScalar : Phase →L[ℝ] (Space3 →ᵇ ℝ) :=
  scalarDerivativeBCF [] (by simp) ∘L positionInput sc

/-- The canonical time component is reconstructed before mollification. -/
def strongReadingGradient {c : Constants} (B : StationaryEnergy c) (z : Phase) (r : Space3) : Form4 :=
  let v := fieldValues c (readingInput B z) r
  let d := fun j => spatialReading j z r
  Fin.cases ((1 + v.lapseCorrection) * rateBCF (velocityInput sc z) r /
    Real.sqrt v.metric.det + ∑ j, v.shift j * d j) d

theorem strongReadingMetric_eq {c : Constants} (B : StationaryEnergy c) {y : Amp}
    (hy : SmoothEnergy y) (r : Space3) :
    strongReadingMetric B (coordinates 2 y) r = liftMetric c y (B.lift y) r := by
  unfold strongReadingMetric readingInput
  rw [fieldValues_eq_baseDensityValues c hy]
  rfl

theorem strongReadingScalar_eq {y : Amp} (hy : SmoothEnergy y) (r : Space3) :
    strongReadingScalar (coordinates 2 y) r = position y sc r :=
  positionInput_apply hy sc r

private theorem spatialReading_eq {y : Amp} (hy : SmoothEnergy y) (j : Axis) (r : Space3) :
    spatialReading j (coordinates 2 y) r = partialD (position y sc) j r := by
  change scalarDerivativeBCF [j] (by simp) (positionInput sc (coordinates 2 y)) r = _
  rw [← scalarDerivativeBCF_partialD]
  exact congrArg (fun f : Space3 → ℝ => partialD f j r) (funext (positionInput_apply hy sc))

theorem strongReadingGradient_eq {c : Constants} (B : StationaryEnergy c) {y : Amp}
    (hy : SmoothEnergy y) (r : Space3) :
    strongReadingGradient B (coordinates 2 y) r = Canonical.scalarGradient c y (B.lift y) r := by
  unfold strongReadingGradient readingInput
  rw [fieldValues_eq_baseDensityValues c hy, rateBCF_velocityInput sc hy]
  simp only [spatialReading_eq hy]
  rfl

private theorem readingInput_field_continuousOn {c : Constants} (B : StationaryEnergy c)
    (T : FieldInput →L[ℝ] ScalarCompletion 2) :
    ContinuousOn (fun zr : Phase × Space3 => fieldBCF T (readingInput B zr.1) zr.2)
      (readingBall B ×ˢ Set.univ) := by
  have hi : ContinuousOn (fun zr : Phase × Space3 => readingInput B zr.1)
      (readingBall B ×ˢ Set.univ) :=
    (readingInput_continuousOn B).comp continuous_fst.continuousOn
      (fun _ h => h.1)
  exact continuous_eval.comp_continuousOn
    (((fieldBCF T).continuous.comp_continuousOn hi).prodMk continuous_snd.continuousOn)

private theorem clm_field_continuous (F : Phase →L[ℝ] (Space3 →ᵇ ℝ)) :
    Continuous (fun zr : Phase × Space3 => F zr.1 zr.2) :=
  continuous_eval.comp ((F.continuous.comp continuous_fst).prodMk continuous_snd)

/-- Joint continuity in strong coordinates and the spatial point of every
entry of the installed metric. -/
theorem strongReadingMetric_continuousOn {c : Constants} (B : StationaryEnergy c) (a b : Index) :
    ContinuousOn (fun zr : Phase × Space3 => strongReadingMetric B zr.1 zr.2 a b)
      (readingBall B ×ˢ Set.univ) := by
  let v (zr : Phase × Space3) := fieldValues c (readingInput B zr.1) zr.2
  let D := readingBall B ×ˢ (Set.univ : Set Space3)
  have hg (i j : Axis) : ContinuousOn (fun zr => (v zr).metric i j) D :=
    continuousOn_const.add (readingInput_field_continuousOn B (metricInput c i j))
  have hn : ContinuousOn (fun zr => 1 + (v zr).lapseCorrection) D :=
    continuousOn_const.add (readingInput_field_continuousOn B lapseInput)
  have hv (i : Axis) : ContinuousOn (fun zr => (v zr).shift i) D :=
    readingInput_field_continuousOn B (shiftInput i)
  revert a b
  refine Fin.cases (Fin.cases ?_ fun j => ?_) (fun i => Fin.cases ?_ fun j => ?_)
  · change ContinuousOn (fun zr => -(1 + (v zr).lapseCorrection)^2 +
        ∑ i, (∑ j, (v zr).metric i j * (v zr).shift j) * (v zr).shift i) D
    exact (hn.pow 2).neg.add (continuousOn_finsetSum _ fun i _ =>
      (continuousOn_finsetSum _ fun j _ => (hg i j).mul (hv j)).mul (hv i))
  · change ContinuousOn (fun zr => ∑ i, (v zr).metric j i * (v zr).shift i) D
    exact continuousOn_finsetSum _ fun i _ => (hg j i).mul (hv i)
  · change ContinuousOn (fun zr => ∑ j, (v zr).metric i j * (v zr).shift j) D
    exact continuousOn_finsetSum _ fun j _ => (hg i j).mul (hv j)
  · exact hg i j

theorem strongReadingScalar_continuous :
    Continuous (fun zr : Phase × Space3 => strongReadingScalar zr.1 zr.2) :=
  clm_field_continuous strongReadingScalar

/-- Joint continuity of the canonical scalar gradient holds at every
positive spatial determinant in the strong ball. -/
theorem strongReadingGradient_continuousOn {c : Constants} (B : StationaryEnergy c) (a : Index) :
    ContinuousOn (fun zr : Phase × Space3 => strongReadingGradient B zr.1 zr.2 a)
      {zr | zr.1 ∈ readingBall B ∧ 0 < (fieldValues c (readingInput B zr.1) zr.2).metric.det} := by
  let v (zr : Phase × Space3) := fieldValues c (readingInput B zr.1) zr.2
  let D := {zr : Phase × Space3 | zr.1 ∈ readingBall B ∧ 0 < (v zr).metric.det}
  have hD : D ⊆ readingBall B ×ˢ Set.univ := fun _ h => ⟨h.1, Set.mem_univ _⟩
  have hg (i j : Axis) : ContinuousOn (fun zr => (v zr).metric i j) D :=
    (continuousOn_const.add (readingInput_field_continuousOn B (metricInput c i j))).mono hD
  have hn : ContinuousOn (fun zr => 1 + (v zr).lapseCorrection) D :=
    (continuousOn_const.add (readingInput_field_continuousOn B lapseInput)).mono hD
  have hv (j : Axis) : ContinuousOn (fun zr => (v zr).shift j) D :=
    (readingInput_field_continuousOn B (shiftInput j)).mono hD
  have hd (j : Axis) : ContinuousOn (fun zr : Phase × Space3 => spatialReading j zr.1 zr.2) D :=
    (clm_field_continuous (spatialReading j)).continuousOn
  have hm : ContinuousOn (fun zr => (v zr).metric) D := by
    apply continuousOn_pi.mpr
    intro i
    exact continuousOn_pi.mpr (hg i)
  have hdet : ContinuousOn (fun zr => (v zr).metric.det) D := continuous_id.matrix_det.comp_continuousOn hm
  have hp := (clm_field_continuous (rateBCF ∘L velocityInput sc)).continuousOn (s := D)
  refine Fin.cases ?_ (fun j => hd j) a
  change ContinuousOn (fun zr => (1 + (v zr).lapseCorrection) * rateBCF (velocityInput sc zr.1) zr.2 /
    Real.sqrt (v zr).metric.det + ∑ j, (v zr).shift j * spatialReading j zr.1 zr.2) D
  exact ((hn.mul hp).div (Real.continuous_sqrt.comp_continuousOn hdet)
    (fun z hz => (Real.sqrt_pos.2 hz.2).ne')).add
    (continuousOn_finsetSum _ fun j _ => (hv j).mul (hd j))

private theorem readingInput_field_contDiffAt {c : Constants} (B : StationaryEnergy c)
    (T : FieldInput →L[ℝ] ScalarCompletion 2) {z : Phase} (hz : z ∈ readingBall B) (r : Space3) :
    ContDiffAt ℝ ∞ (fun z => scalarValue r (T (readingInput B z))) z :=
  ((scalarValue r ∘L T).contDiff.contDiffAt).comp z (readingInput_analytic B hz).contDiffAt

/-- At a fixed spatial point the selected metric entries are smooth in the
strong coordinate ball. -/
theorem strongReadingMetric_contDiffAt {c : Constants} (B : StationaryEnergy c) {z : Phase}
    (hz : z ∈ Metric.ball 0 B.radius) (r : Space3) (a b : Index) :
    ContDiffAt ℝ ∞ (fun z => strongReadingMetric B z r a b) z := by
  let v (z : Phase) := fieldValues c (readingInput B z) r
  have hg (i j : Axis) : ContDiffAt ℝ ∞ (fun z => (v z).metric i j) z :=
    contDiffAt_const.add (readingInput_field_contDiffAt B (metricInput c i j) hz r)
  have hn : ContDiffAt ℝ ∞ (fun z => 1 + (v z).lapseCorrection) z :=
    contDiffAt_const.add (readingInput_field_contDiffAt B lapseInput hz r)
  have hv (i : Axis) : ContDiffAt ℝ ∞ (fun z => (v z).shift i) z :=
    readingInput_field_contDiffAt B (shiftInput i) hz r
  revert a b
  refine Fin.cases (Fin.cases ?_ fun j => ?_) (fun i => Fin.cases ?_ fun j => ?_)
  · change ContDiffAt ℝ ∞ (fun z => -(1 + (v z).lapseCorrection)^2 +
        ∑ i, (∑ j, (v z).metric i j * (v z).shift j) * (v z).shift i) z
    fun_prop
  · change ContDiffAt ℝ ∞ (fun z => ∑ i, (v z).metric j i * (v z).shift i) z
    fun_prop
  · change ContDiffAt ℝ ∞ (fun z => ∑ j, (v z).metric i j * (v z).shift j) z
    fun_prop
  · exact hg i j

/-- The gradient is smooth at fixed spatial points where the determinant
of the selected spatial metric is positive. -/
theorem strongReadingGradient_contDiffAt {c : Constants} (B : StationaryEnergy c) {z : Phase}
    (hz : z ∈ Metric.ball 0 B.radius) (r : Space3)
    (hdet : 0 < (spatialBlock (strongReadingMetric B z r)).det) (a : Index) :
    ContDiffAt ℝ ∞ (fun z => strongReadingGradient B z r a) z := by
  let v (z : Phase) := fieldValues c (readingInput B z) r
  change 0 < (v z).metric.det at hdet
  have hg (i j : Axis) : ContDiffAt ℝ ∞ (fun z => (v z).metric i j) z :=
    contDiffAt_const.add (readingInput_field_contDiffAt B (metricInput c i j) hz r)
  have hn : ContDiffAt ℝ ∞ (fun z => 1 + (v z).lapseCorrection) z :=
    contDiffAt_const.add (readingInput_field_contDiffAt B lapseInput hz r)
  have hv (j : Axis) : ContDiffAt ℝ ∞ (fun z => (v z).shift j) z :=
    readingInput_field_contDiffAt B (shiftInput j) hz r
  have hd (j : Axis) : ContDiffAt ℝ ∞ (fun z => spatialReading j z r) z :=
    (BoundedContinuousFunction.evalCLM ℝ r ∘L spatialReading j).contDiff.contDiffAt
  have hm : ContDiffAt ℝ ∞ (fun z => (v z).metric.det) z := by
    simp only [Matrix.det_apply]
    fun_prop
  have hp : ContDiffAt ℝ ∞ (fun z => rateBCF (velocityInput sc z) r) z :=
    (BoundedContinuousFunction.evalCLM ℝ r ∘L rateBCF ∘L velocityInput sc).contDiff.contDiffAt
  refine Fin.cases ?_ (fun j => hd j) a
  change ContDiffAt ℝ ∞ (fun z => (1 + (v z).lapseCorrection) * rateBCF (velocityInput sc z) r /
    Real.sqrt (v z).metric.det + ∑ j, (v z).shift j * spatialReading j z r) z
  have hsum : ContDiffAt ℝ ∞ (fun z => ∑ j, (v z).shift j * spatialReading j z r) z := by
    fun_prop
  exact ((hn.mul hp).div (hm.sqrt hdet.ne') (Real.sqrt_pos.2 hdet).ne').add hsum

private theorem readingBall_mem_nhds {c : Constants} (B : StationaryEnergy c) {p : Phase × Space3}
    (hp : p.1 ∈ readingBall B) : readingBall B ×ˢ (Set.univ : Set Space3) ∈ 𝓝 p :=
  (Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨hp, Set.mem_univ _⟩

theorem strongReadingMetric_continuousAt {c : Constants} (B : StationaryEnergy c)
    {p : Phase × Space3} (hp : p.1 ∈ readingBall B) (i j : Index) :
    ContinuousAt (fun zr : Phase × Space3 => strongReadingMetric B zr.1 zr.2 i j) p :=
  ((strongReadingMetric_continuousOn B i j) p ⟨hp, Set.mem_univ _⟩).continuousAt
    (readingBall_mem_nhds B hp)

theorem strongReadingGradient_continuousAt {c : Constants} (B : StationaryEnergy c)
    {p : Phase × Space3} (hp : p.1 ∈ readingBall B)
    (hdet : 0 < (spatialBlock (strongReadingMetric B p.1 p.2)).det) (i : Index) :
    ContinuousAt (fun zr : Phase × Space3 => strongReadingGradient B zr.1 zr.2 i) p := by
  let D := {zr : Phase × Space3 | zr.1 ∈ readingBall B ∧
    0 < (fieldValues c (readingInput B zr.1) zr.2).metric.det}
  have hd : ContinuousAt (fun zr : Phase × Space3 => (spatialBlock (strongReadingMetric B zr.1 zr.2)).det) p := by
    apply continuous_id.matrix_det.continuousAt.comp
    apply continuousAt_pi.mpr
    intro i
    exact continuousAt_pi.mpr fun j => strongReadingMetric_continuousAt B hp i.succ j.succ
  have hD : D ∈ 𝓝 p := by
    have hpos : ∀ᶠ q : Phase × Space3 in 𝓝 p,
        0 < (spatialBlock (strongReadingMetric B q.1 q.2)).det :=
      hd.eventually (eventually_gt_nhds hdet)
    filter_upwards [readingBall_mem_nhds B hp, hpos] with q hq hqd
    exact ⟨hq.1, hqd⟩
  exact ((strongReadingGradient_continuousOn B i) p ⟨hp, hdet⟩).continuousAt hD

theorem reading_coordinates_ball {c : Constants} (B : StationaryEnergy c) {y : Amp}
    (hy : inBall B.radius y) : coordinates 2 y ∈ readingBall B := by
  rw [readingBall, Metric.mem_ball, dist_zero_right]
  exact (coordinates_norm_le_xNorm hy.1).trans_lt hy.2

theorem reading_metric_det_pos {c : Constants} (B : StationaryEnergy c) {y : Amp}
    (hy : inBall B.radius y) (hs : SmoothEnergy y) (r : Space3) :
    0 < (spatialBlock (strongReadingMetric B (coordinates 2 y) r)).det := by
  rw [strongReadingMetric_eq B hs, liftMetric, Canonical.Energy.spatialBlock_assemble]
  exact (((B.constrained y hy hs).1.margins r).1).det_pos

/-- Evaluation at fixed finite basis coordinates factors through a continuous
linear map into the strong phase space. -/
def readingPhase (b : ℕ → Amp) (n : ℕ) : (Fin n → ℝ) →L[ℝ] Phase :=
  ∑ j : Fin n, (ContinuousLinearMap.proj j).smulRight (coordinates 2 (b j.val))

theorem readingPhase_eq {b : ℕ → Amp} (hb : XBasis b) {n : ℕ} (u : Fin n → ℝ) :
    readingPhase b n u = coordinates 2 (combination b u) := by
  have hx (j : Fin n) : X 2 (b j.val) := xWeight_annular_amp (hb.1 j.val) 2
  rw [readingPhase, sum_apply, combination,
    (coordinates_sum Finset.univ (fun j => x_smul (u j) (hx j))).2.1]
  exact Finset.sum_congr rfl fun j _ => (coordinates_smul (u j) (hx j)).symm

end QG.Scalar.Fields
