import QG.Geometry.Constraints.LapseRotation
import QG.Geometry.Constraints.LieRotation
import QG.Geometry.Constraints.RateRegularity
import QG.Geometry.Constraints.StressRotation
import QG.Geometry.Constraints.LabelRotation
import QG.Geometry.Constraints.GaugeLift

/-! Both parts of the gauge bracket have weight −2 under similarities.
The momentum equation uses the Lie derivative of a density. -/

noncomputable section
open Matrix
namespace QG.Geometry.SpatialSimilarity
open ScalarModel

variable (T : SpatialSimilarity) {c : Constants} {z : Fields} {p : Potentials}

private def rateMatrix (c : Constants) (z : Fields) (p : Potentials)
    (n : Function3) (V : Vector3) (x : Space3) : Mat3 :=
  Matrix.of fun i j => metricRate c z p n V i j x

private theorem rate_eq (c : Constants) (z : Fields) (p : Potentials)
    (n : Function3) (V : Vector3) (x : Space3) :
    let H := z.metric c p x
    let P := z.momentum c p x
    rateMatrix c z p n V x =
      (n x * 2 * c.gamma / Real.sqrt H.det) •
        (H * P * H - (dot3 H P / 2) • H) +
      Matrix.of fun i j => lieMetric (z.metric c p) V i j x := by
  ext i j
  simp only [rateMatrix, metricRate, normalSpeed, Matrix.of_apply, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem rate_matrix (n : Function3) (V : Vector3)
    (hh : MatSmooth 1 (z.metric c p)) (hY : ∀ i, Differentiable ℝ (p.Y i))
    (hV : ∀ i, Differentiable ℝ (V i)) (x : Space3) :
    rateMatrix c (T.data z) (T.potentials p) (n ∘ T.point) (T.vector V) x =
      T.length⁻¹ • T.mat (rateMatrix c z p n V (T.point x)) := by
  rw [rate_eq, rate_eq]
  rw [T.data_metric, T.data_momentum z c p hY, T.lie_metric hh hV]
  have hd (H P : Mat3) : dot3 (T.mat H) (T.length⁻¹ • T.mat P) =
      T.length⁻¹ * dot3 H P := by
    rw [dot3_trace, dot3_trace, Matrix.mul_smul, T.mat_transpose, ← T.mat_mul, Matrix.trace_smul,
      T.mat_trace, smul_eq_mul]
  simp only [Pi.smul_apply, Function.comp_apply, metric, T.mat_det, hd, T.mat_add, T.mat_sub, T.mat_smul,
    T.mat_mul, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem traceFree_eq (A : Mat3) :
    traceFree A = A - (A.trace / 3) • (1 : Mat3) := by
  ext i j
  simp only [traceFree, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, kr, Matrix.trace, Matrix.diag_apply]
  ring

private theorem traceFree_mat (r : ℝ) (A : Mat3) :
    traceFree (r • T.mat A) = r • T.mat (traceFree A) := by
  rw [traceFree_eq, traceFree_eq, Matrix.trace_smul, T.mat_trace, T.mat_sub, T.mat_smul,
    T.mat_one, smul_sub, smul_smul, smul_eq_mul, mul_div_assoc]

private theorem traceFree_smooth {A : Metric3} (hA : MatSmooth 1 A) :
    MatSmooth 1 (fun x => traceFree (A x)) := by
  intro i j
  exact (hA i j).sub ((contDiff_const.mul (ContDiff.sum fun k _ => hA k k)).div_const _)

theorem gauge_shift (n : Function3) (V : Vector3)
    (hh : MatSmooth 2 (z.metric c p)) (hd : ∀ x, 0 < (z.metric c p x).det)
    (hP : MatSmooth 1 (z.momentum c p)) (hY : ∀ i, Differentiable ℝ (p.Y i))
    (hn : ContDiff ℝ 1 n) (hV : ∀ i, ContDiff ℝ 2 (V i)) (i : Axis) (x : Space3) :
    gaugeShift c (T.data z) (T.potentials p) (n ∘ T.point) (T.vector V) i x =
      T.length⁻¹ ^ 2 * T.vec (fun j => gaugeShift c z p n V j (T.point x)) i := by
  let A : Metric3 := fun y => traceFree (rateMatrix c z p n V y)
  let B : Metric3 := fun y =>
    traceFree (rateMatrix c (T.data z) (T.potentials p) (n ∘ T.point) (T.vector V) y)
  have ha : MatSmooth 1 A := traceFree_smooth (metricRate_smooth c z p n V hh hd hP hn hV)
  have hb : B = T.length⁻¹ • T.metric A := by
    funext y
    exact (congrArg traceFree (T.rate_matrix n V (hh.of_le (by decide)) hY
      (fun j => (hV j).differentiable (by decide)) y)).trans (T.traceFree_mat _ _)
  change (∑ k, entryD B k i k x) =
    T.length⁻¹ ^ 2 * T.vec (fun j => ∑ k, entryD A k j k (T.point x)) i
  have he (k : Axis) : entryD B k i k x = T.length⁻¹ * entryD (T.metric A) k i k x := by
    simp only [hb, entryD, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, partialD_scale]
  simp only [he, ← Finset.mul_sum, T.div_metric ha, pow_two, mul_assoc]

theorem gauge_trace (n : Function3) (V : Vector3)
    (hh : MatSmooth 2 (z.metric c p)) (hd : ∀ x, 0 < (z.metric c p x).det)
    (hP : MatSmooth 1 (z.momentum c p)) (hY : ∀ i, Differentiable ℝ (p.Y i))
    (hφ : Differentiable ℝ z.phi) (hn : ContDiff ℝ 2 n)
    (hV : ∀ i, Differentiable ℝ (V i)) (x : Space3) :
    gaugeTrace c (T.data z) (T.potentials p) (n ∘ T.point) (T.vector V) x =
      T.length⁻¹ ^ 2 * gaugeTrace c z p n V (T.point x) := by
  have hm := T.data_metric z c p
  have hπ := T.data_momentum z c p hY
  simp only [gaugeTrace, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [T.unitStress_trace c z p hh hd hφ hm hπ, hm, hπ,
    T.lie_momentum_trace hP hV, T.lapse_trace c (hh.of_le (by decide)) hn]
  simp only [Function.comp_apply]
  ring

theorem preserves {w : Potentials}
    (hh : MatSmooth 2 (z.metric c p)) (hd : ∀ x, 0 < (z.metric c p x).det)
    (hP : MatSmooth 1 (z.momentum c p)) (hY : ∀ i, Differentiable ℝ (p.Y i))
    (hφ : Differentiable ℝ z.phi) (hn : ContDiff ℝ 2 w.u)
    (hV : ∀ i, ContDiff ℝ 2 (w.Y i)) (hw : PreservesGauge c z p w) :
    PreservesGauge c (T.data z) (T.potentials p) (T.potentials w) := by
  have ht : ContDiff ℝ 2 (1 + w.u) := contDiff_const.add hn
  funext b
  obtain ⟨i, x⟩ := b
  cases i with
  | none =>
    change gaugeTrace c (T.data z) (T.potentials p) ((1 + w.u) ∘ T.point) (T.vector w.Y) x = 0
    have he : gaugeTrace c z p (1 + w.u) w.Y (T.point x) = 0 := congrFun hw (none, T.point x)
    rw [T.gauge_trace _ _ hh hd hP hY hφ ht (fun i => (hV i).differentiable (by decide)),
      he, mul_zero]
  | some i =>
    change gaugeShift c (T.data z) (T.potentials p) ((1 + w.u) ∘ T.point) (T.vector w.Y) i x = 0
    have he : (fun j => gaugeShift c z p (1 + w.u) w.Y j (T.point x)) = 0 :=
      funext fun j => congrFun hw (some j, T.point x)
    rw [T.gauge_shift _ _ hh hd hP hY (ht.of_le (by decide)) hV, he, vec, Matrix.mulVec_zero,
      Pi.zero_apply, mul_zero]

end QG.Geometry.SpatialSimilarity
