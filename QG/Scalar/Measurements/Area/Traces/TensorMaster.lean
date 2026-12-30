import QG.Scalar.Measurements.Area.Traces.TensorPhase
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleOpticalOde

/-! Differentiation of the tensor radial master for an annular momentum packet. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Barriers
open scoped Topology Interval

namespace QG.Scalar.Measurements.Area.Cone

open private expTerm expTerm_norm_summable degreeMultiplier_norm_le raiseAll_exp_hasSum
  from QG.Scalar.Measurements.Area.Traces.ScalarPhase
open private raisedExp raisedExpSlope raisedExp_hasDeriv from QG.Scalar.Measurements.Area.Traces.TensorPhase

private def tensorFrequency (k : Space3) : ℂ := Complex.I*(2*‖k‖ : ℝ)

private theorem tensorFrequency_continuous : Continuous tensorFrequency := by unfold tensorFrequency; fun_prop

private theorem tensorFrequency_norm (k : Space3) : ‖tensorFrequency k‖ = 2*‖k‖ := by
  unfold tensorFrequency
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private theorem raisedExp_measurable (l : ℕ) : Measurable (fun p : Space3 × ℝ =>
    raisedExp l (tensorFrequency p.1) p.2) := by
  simp only [raisedExp, ← (raiseAll_exp_hasSum l _ _).tsum_eq]
  apply Measurable.tsum
  exact fun m => (show Continuous (fun p : Space3 × ℝ =>
    (degreeMultiplier l m : ℂ) * expTerm (tensorFrequency p.1*(p.2 : ℂ)) m) by
      unfold expTerm tensorFrequency
      fun_prop).measurable

private theorem raisedExpSlope_measurable (l : ℕ) : Measurable (fun p : Space3 × ℝ =>
    raisedExpSlope l (tensorFrequency p.1) p.2) := by
  unfold raisedExpSlope
  apply Measurable.tsum
  exact fun m => (show Continuous (fun p : Space3 × ℝ =>
    (degreeMultiplier l (↑(m+1 : ℕ)) : ℂ) * tensorFrequency p.1 *
      expTerm (tensorFrequency p.1*(p.2 : ℂ)) m) by
      unfold expTerm tensorFrequency
      fun_prop).measurable

private theorem expTerm_norm_le_of_le {x : ℂ} {L : ℝ} (hL : ‖x‖ ≤ L) (m : ℕ) :
    ‖expTerm x m‖ ≤ ‖expTerm (L : ℂ) m‖ := by
  rw [expTerm, expTerm, norm_div, norm_div, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg ((norm_nonneg _).trans hL)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hL _) (norm_nonneg _)

private theorem raisedExp_uniform (l : ℕ) {a : ℂ} {r R : ℝ} (h : ‖a*(r : ℂ)‖ ≤ R) :
    ‖raisedExp l a r‖ ≤ ∑' m, ‖expTerm (R : ℂ) m‖ := by
  let F (m : ℕ) := (degreeMultiplier l m : ℂ)*expTerm (a*(r : ℂ)) m
  have hN (m : ℕ) : ‖F m‖ ≤ ‖expTerm (R : ℂ) m‖ := by
    dsimp only [F]
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_of_le_one_left (norm_nonneg _) (degreeMultiplier_norm_le l m)).trans
      (expTerm_norm_le_of_le h m)
  have hS := Summable.of_nonneg_of_le (fun m => norm_nonneg (F m)) hN (expTerm_norm_summable R)
  rw [raisedExp, ← (raiseAll_exp_hasSum l a r).tsum_eq]
  exact (norm_tsum_le_tsum_norm hS).trans (hS.tsum_le_tsum hN (expTerm_norm_summable R))

private theorem raisedExpSlope_uniform (l : ℕ) {a : ℂ} {r R K : ℝ}
    (h : ‖a*(r : ℂ)‖ ≤ R) (hK : ‖a‖ ≤ K) :
    ‖raisedExpSlope l a r‖ ≤ K * ∑' m, ‖expTerm (R : ℂ) m‖ := by
  let F (m : ℕ) := (degreeMultiplier l (↑(m+1 : ℕ)) : ℂ)*a*expTerm (a*(r : ℂ)) m
  let B (m : ℕ) := K*‖expTerm (R : ℂ) m‖
  have hN (m : ℕ) : ‖F m‖ ≤ B m := by
    dsimp only [F, B]
    rw [norm_mul, norm_mul, Complex.norm_real]
    exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (degreeMultiplier_norm_le l (m+1))).trans hK)
      (expTerm_norm_le_of_le h m) (norm_nonneg _) ((norm_nonneg _).trans hK)
  have hB : Summable B := (expTerm_norm_summable R).mul_left K
  have hS := Summable.of_nonneg_of_le (fun m => norm_nonneg (F m)) hN hB
  change ‖∑' m, F m‖ ≤ _
  rw [← (expTerm_norm_summable (R : ℂ)).tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hS).trans (hS.tsum_le_tsum hN hB)

private def tensorMasterSpeed (l : ℕ) (w : Space3 → ℂ) (r : ℝ) : ℝ :=
  (∫ k, w k * raisedExp l (tensorFrequency k) r).re

private def tensorMaster (l : ℕ) (w : Space3 → ℂ) (r : ℝ) : ℝ :=
  ∫ t in 0..r, tensorMasterSpeed l w t

private theorem tensorMasterSpeed_data {l : ℕ} (hl : 0 < l) {w : Space3 → ℂ} (hw : Integrable w)
    {b : ℝ} (hb : 0 ≤ b) (hSupp : ∀ k, b < ‖k‖ → w k = 0) (r : ℝ) :
    Integrable (fun k => w k*raisedExp l (tensorFrequency k) r) ∧
      Integrable (fun k => w k*raisedExpSlope l (tensorFrequency k) r) ∧
      HasDerivAt (tensorMasterSpeed l w)
        (∫ k, w k * raisedExpSlope l (tensorFrequency k) r).re r := by
  let K := 2*b
  let R := K*(|r|+1)
  let M := ∑' m, ‖expTerm (R : ℂ) m‖
  let F (t : ℝ) (k : Space3) := w k*raisedExp l (tensorFrequency k) t
  let D (t : ℝ) (k : Space3) := w k*raisedExpSlope l (tensorFrequency k) t
  have hF (t : ℝ) : AEStronglyMeasurable (F t) volume :=
    hw.aestronglyMeasurable.mul
      (raisedExp_measurable l |>.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hD : AEStronglyMeasurable (D r) volume :=
    hw.aestronglyMeasurable.mul
      (raisedExpSlope_measurable l |>.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hM (k : Space3) (hk : ‖k‖ ≤ b) (t : ℝ) (ht : t ∈ ball r 1) :
      ‖tensorFrequency k*(t : ℂ)‖ ≤ R ∧ ‖tensorFrequency k‖ ≤ K := by
    have hK : ‖tensorFrequency k‖ ≤ K := by
      rw [tensorFrequency_norm]
      exact mul_le_mul_of_nonneg_left hk (by norm_num)
    have ht' : |t-r| < 1 := by simpa only [mem_ball, Real.dist_eq] using ht
    have htR : |t| ≤ |r|+1 := by
      rw [show t = r+(t-r) by ring]
      exact (abs_add_le _ _).trans (add_le_add_right ht'.le _)
    refine ⟨?_,hK⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hK htR (abs_nonneg _) (by dsimp [K]; positivity)
  have hFM (k : Space3) : ‖F r k‖ ≤ ‖w k‖*M := by
    by_cases hk : ‖k‖ ≤ b
    · dsimp only [F]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (raisedExp_uniform l (hM k hk r (mem_ball_self zero_lt_one)).1)
        (norm_nonneg _)
    · simp [F, hSupp k (lt_of_not_ge hk)]
  have hDM (k : Space3) (t : ℝ) (ht : t ∈ ball r 1) : ‖D t k‖ ≤ ‖w k‖*(K*M) := by
    by_cases hk : ‖k‖ ≤ b
    · dsimp only [D]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (raisedExpSlope_uniform l (hM k hk t ht).1 (hM k hk t ht).2)
        (norm_nonneg _)
    · simp [D, hSupp k (lt_of_not_ge hk)]
  have hFr := (hw.norm.mul_const M).mono' (hF r) (ae_of_all _ hFM)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := D) (bound := fun k => ‖w k‖*(K*M)) (ball_mem_nhds _ zero_lt_one)
    (Eventually.of_forall hF) hFr
    hD (ae_of_all _ hDM) (hw.norm.mul_const _) (ae_of_all _ fun k t _ =>
      (raisedExp_hasDeriv hl (tensorFrequency k) t).const_mul (w k))
  exact ⟨hFr, h.1, Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h.2⟩

private theorem tensorMasterSpeed_hasDeriv {l : ℕ} (hl : 0 < l) {w : Space3 → ℂ} (hw : Integrable w)
    {b : ℝ} (hb : 0 ≤ b) (hSupp : ∀ k, b < ‖k‖ → w k = 0) (r : ℝ) :
    HasDerivAt (tensorMasterSpeed l w)
      (∫ k, w k * raisedExpSlope l (tensorFrequency k) r).re r :=
  (tensorMasterSpeed_data hl hw hb hSupp r).2.2

private theorem tensorMaster_hasDeriv {l : ℕ} (hl : 0 < l) {w : Space3 → ℂ} (hw : Integrable w)
    {b : ℝ} (hb : 0 ≤ b) (hSupp : ∀ k, b < ‖k‖ → w k = 0) (r : ℝ) :
    HasDerivAt (tensorMaster l w) (tensorMasterSpeed l w r) r := by
  have hC : Continuous (tensorMasterSpeed l w) := continuous_iff_continuousAt.mpr
    fun t => (tensorMasterSpeed_hasDeriv hl hw hb hSupp t).continuousAt
  exact intervalIntegral.integral_hasDerivAt_right (hC.intervalIntegrable 0 r)
    (hC.stronglyMeasurableAtFilter volume (𝓝 r)) hC.continuousAt

private theorem tensorMaster_weighted_hasSecond {l : ℕ} (hl : 0 < l) {w : Space3 → ℂ}
    (hw : Integrable w) {b : ℝ} (hb : 0 ≤ b)
    (hSupp : ∀ k, b < ‖k‖ → w k = 0) (r : ℝ) :
    HasDerivAt (deriv (fun t => t*tensorMaster l w t))
      (2*tensorMasterSpeed l w r + r*(∫ k, w k*raisedExpSlope l (tensorFrequency k) r).re) r := by
  have hD (t : ℝ) : deriv (fun u => u*tensorMaster l w u) t =
      tensorMaster l w t+t*tensorMasterSpeed l w t := by
    rw [((hasDerivAt_id' t).fun_mul (tensorMaster_hasDeriv hl hw hb hSupp t)).deriv]
    simp only [one_mul]
  rw [show deriv (fun t => t*tensorMaster l w t) = _ from funext hD]
  apply ((tensorMaster_hasDeriv hl hw hb hSupp r).add
    ((hasDerivAt_id' r).fun_mul (tensorMasterSpeed_hasDeriv hl hw hb hSupp r))).congr_deriv
  ring

end QG.Scalar.Measurements.Area.Cone
