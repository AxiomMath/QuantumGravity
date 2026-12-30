import QG.Scalar.Measurements.Area.Traces.Offset
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingScreenAdjoint

/-! The sphere adjoint transfers the one angular derivative to a fixed
smooth weight. The resulting integral contains only the metric and the
spatial offset divided by its affine radius. -/

noncomputable section

open Filter Set MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Measurements.Area.Sky

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Barriers
open private freeMetricEntry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private tensorModeExtension tensorModeExtension_eq tensorModeExtension_smooth
  from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingScreenAdjoint
open private flatFaceSphereDiv_adjoint_global flatFaceSphereDiv_smooth flatFaceSpherePartial_smooth
  from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereAdjoint
open private solid_continuous_integrable from QG.Scalar.Measurements.Area.Focusing.AngularGreen

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance

set_option maxHeartbeats 800000

variable {c : Constants} {I : Band} {z : Amp} {t : ℝ}

def weight (j : ModeIndex) (b : Axis) (n : Angle) :=
  flatFaceSphereDiv (fun i x => tensorModeExtension j x i b) n.val

theorem weight_continuous (j : ModeIndex) (b : Axis) : Continuous (weight j b) :=
  ((flatFaceSphereDiv_smooth (m := 0) (fun i =>
    (tensorModeExtension_smooth j i b).of_le (by simp))).continuous.comp continuous_subtype_val)

theorem harmonic_continuous (j : ModeIndex) (i b : Axis) :
    Continuous (fun n : Angle => tensorHarmonic modes j n.val i b) := by
  simp_rw [← tensorModeExtension_eq]
  exact (tensorModeExtension_smooth j i b).continuous.comp continuous_subtype_val

namespace Observer

def direct (_o : Observer c I z) (j : ModeIndex) (t : ℝ) (n : Angle) :=
  let S := tensorHarmonic modes j n.val
  metricDot c z (line (vertex I) n.val t) S - metricDot c z (vertex I) S

def readout (o : Observer c I z) (j : ModeIndex) (t : ℝ) (n : Angle) :=
  o.direct j t n - 2 * ∑ b : Axis, weight j b n * (o.drift n b t / t)

def response (o : Observer c I z) (j : ModeIndex) (t : ℝ) :=
  t * (∫ n, o.readout j t n ∂solid) / c.kappa

theorem direct_continuous (o : Observer c I z) (j : ModeIndex) :
    Continuous (fun q : ℝ × Angle => o.direct j q.1 q.2) := by
  have hX : Continuous (fun q : ℝ × Angle => line (vertex I) q.2.val q.1) :=
    continuous_const.add (continuous_fst.smul (continuous_const.prodMk continuous_snd.subtype_val))
  have hH (i b : Axis) : Continuous (fun p => freeMetricEntry c z p i b) :=
    (o.tangent.entry o.field i.succ b.succ).continuous
  have hS (i b : Axis) := (harmonic_continuous j i b).comp (continuous_snd (X := ℝ))
  simp only [direct,metricDot,dot3,Matrix.of_apply]
  exact (continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun b _ =>
    ((hH i b).comp hX).mul (hS i b)).sub
      (continuous_finsetSum Finset.univ fun i _ => continuous_finsetSum Finset.univ fun b _ =>
        (continuous_const (y := freeMetricEntry c z (vertex I) i b)).mul (hS i b))

theorem drift_continuous (o : Observer c I z) (b : Axis) (ht : 0 ≤ t) :
    Continuous (fun n : Angle => o.drift n b t) :=
  (offsetEntry_smooth o.field o.atTip ht b).continuous.comp continuous_subtype_val

theorem readout_continuous (o : Observer c I z) (j : ModeIndex) (ht : 0 ≤ t) :
    Continuous (o.readout j t) :=
  ((o.direct_continuous j).comp (f := fun n : Angle => (t,n)) (continuous_const.prodMk continuous_id')).sub
    (continuous_const.mul (continuous_finsetSum _ fun b _ =>
      (weight_continuous j b).mul ((o.drift_continuous b ht).div_const t)))

theorem readout_integrable (o : Observer c I z) (j : ModeIndex) (ht : 0 ≤ t) :
    Integrable (o.readout j t) solid :=
  (o.readout_continuous j ht).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem angular_part (o : Observer c I z) (j : ModeIndex) (ht : 0 ≤ t) :
    let F (b : Axis) := offsetEntry o.g (vertex I) o.E t b
    let A (n : Angle) := ∑ b : Axis, ∑ i : Axis,
      tensorHarmonic modes j n.val i b * flatFaceSpherePartial (F b) i n.val
    let B (n : Angle) := ∑ b : Axis, weight j b n * o.drift n b t
    Integrable A solid ∧ Integrable B solid ∧ (∫ n,A n ∂solid) = -(∫ n,B n ∂solid) := by
  intro F A B
  have hf (b : Axis) : ContDiff ℝ 1 (F b) := offsetEntry_smooth o.field o.atTip ht b
  let V (b i : Axis) (x : Space3) := tensorModeExtension j x i b
  have hv (b i : Axis) : ContDiff ℝ 1 (V b i) := (tensorModeExtension_smooth j i b).of_le (by simp)
  have ha (b : Axis) : Integrable (fun n : Angle => ∑ i : Axis,
      tensorHarmonic modes j n.val i b * flatFaceSpherePartial (F b) i n.val) solid := by
    simp_rw [← tensorModeExtension_eq]
    exact solid_continuous_integrable (continuous_finsetSum _ fun i _ =>
      (hv b i).continuous.mul (flatFaceSpherePartial_smooth (m := 0) (hf b) i).continuous)
  have hb (b : Axis) : Integrable (fun n : Angle => weight j b n * o.drift n b t) solid :=
    ((weight_continuous j b).mul (o.drift_continuous b ht)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨integrable_finsetSum _ (fun b _ => ha b),integrable_finsetSum _ (fun b _ => hb b),?_⟩
  unfold A B
  rw [integral_finsetSum _ (fun b _ => ha b), integral_finsetSum _ (fun b _ => hb b),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [← tensorModeExtension_eq]
  exact (neg_eq_iff_eq_neg.mp (flatFaceSphereDiv_adjoint_global (hv b) (hf b)).symm)

theorem response_eq (o : Observer c I z) (j : ModeIndex) (ht : 0 < t) :
    o.response j t = t / c.kappa * readTensor modes j (fun n =>
      deriv (fun a => shape (o.g a) (o.U a) n t) 0) := by
  let A (n : Angle) := ∑ b : Axis, ∑ i : Axis, tensorHarmonic modes j n.val i b *
    flatFaceSpherePartial (offsetEntry o.g (vertex I) o.E t b) i n.val
  let B (n : Angle) := ∑ b : Axis, weight j b n * o.drift n b t
  obtain ⟨ha,hb,he⟩ : Integrable A solid ∧ Integrable B solid ∧
      (∫ n,A n ∂solid) = -(∫ n,B n ∂solid) := o.angular_part j ht.le
  have h₁ (n : Angle) : t * o.readout j t n = t * o.direct j t n - 2 * B n := by
    simp only [readout, ← mul_div_assoc, ← Finset.sum_div, B]
    field_simp
  have h₂ : Integrable (fun n => t * o.direct j t n) solid := by
    have hc : Continuous (o.direct j t) :=
      (o.direct_continuous j).comp (f := fun n : Angle => (t,n)) (continuous_const.prodMk continuous_id')
    exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _
  have h₃ (n : Angle) : t * dot3 (deriv (fun a => shape (o.g a) (o.U a) n.val t) 0)
      (tensorHarmonic modes j n.val) = t * o.direct j t n + 2 * A n :=
    shape_screen o.field o.atTip o.tangent n ht j
  rw [response, readTensor,div_mul_eq_mul_div,← integral_const_mul,← integral_const_mul]
  simp_rw [h₁,h₃]
  rw [integral_sub h₂ (hb.const_mul _),integral_add h₂ (ha.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul,he]
  ring

theorem response_flat (c : Constants) (I : Band) (hz : Annular z) (j : ModeIndex) :
    EqOn ((flatObserver c I hz).response j)
      (fun t => t * matchedScreenStrain c modes z (flatObserver c I hz).U j t)
      (Ioi (0 : ℝ)) := by
  intro t ht
  rw [response_eq _ _ ht,div_mul_eq_mul_div]
  exact (mul_div_assoc _ _ _)

end Observer
end QG.Scalar.Measurements.Area.Sky
