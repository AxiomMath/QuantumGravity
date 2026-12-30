import QG.Scalar.Scattering.UpperClock.Operators.UpperFitSpectral
import QG.Canonical.CellFrame
import QG.Scalar.Scattering.Delay.DelayGeneratorSandwich
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-! Rounding the compressed coarse cut with quantitative operator error. -/

noncomputable section
open Set Filter
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical

variable {H : Hilbert}

private def trialStep (t : ℝ) : ℝ :=
  Real.smoothTransition (2 * t - 1/2)

private theorem trialStep_continuous : Continuous trialStep := by
  apply Real.smoothTransition.continuous.comp
  fun_prop

private theorem trialStep_zero {t : ℝ} (ht : t ≤ 1/4) : trialStep t = 0 := by
  unfold trialStep
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem trialStep_one {t : ℝ} (ht : 3/4 ≤ t) : trialStep t = 1 := by
  unfold trialStep
  exact Real.smoothTransition.one_of_one_le (by linarith)

/-- On the gapped coarse compression this is the continuous representative
of the half-axis spectral cut. -/
def roundedTrialCut (T : Op H) : Op H := cfc trialStep T

private theorem trialCut_defect_spectrum (T : Op H) (hT : IsSelfAdjoint T)
    {δ : ℝ} (hδ : ‖T * T - T‖ ≤ δ) {t : ℝ} (ht : t ∈ spectrum ℝ T) :
    |t * t - t| ≤ δ := by
  have h := norm_apply_le_norm_cfc (fun s : ℝ => s * s - s) T ht
    (by fun_prop) hT
  change |t*t-t| ≤ ‖cfc (fun s : ℝ => id s * id s - id s) T‖ at h
  rw [cfc_sub (fun s : ℝ => id s * id s) id T,
    cfc_mul id id T, cfc_id (R := ℝ) (a := T) hT] at h
  exact h.trans hδ

/-- Near idempotence creates a gap around the exact rounding threshold.
No atomicity assumption at one half is needed for this second cut. -/
theorem roundedTrialCut_projection (T : Op H) (hT : IsSelfAdjoint T)
    {δ : ℝ} (hδ : ‖T * T - T‖ ≤ δ) (hsmall : δ < 3/16) :
    CellFrame.IsProjection (roundedTrialCut T) ∧ ‖roundedTrialCut T - T‖ ≤ 2 * δ := by
  classical
  have hgap {t : ℝ} (ht : t ∈ spectrum ℝ T) : t ≤ 1/4 ∨ 3/4 ≤ t := by
    by_contra! h
    have hd := trialCut_defect_spectrum T hT hδ ht
    have hp := mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)
    linarith [neg_le_abs (t*t-t)]
  have hc : ContinuousOn trialStep (spectrum ℝ T) := trialStep_continuous.continuousOn
  refine ⟨⟨cfc_predicate trialStep T, ?_⟩, ?_⟩
  · rw [roundedTrialCut, ← cfc_mul trialStep trialStep T hc hc]
    apply cfc_congr
    intro t ht
    rcases hgap ht with h | h
    · simp [trialStep_zero h]
    · simp [trialStep_one h]
  · have he : cfc (fun t : ℝ => trialStep t - id t) T = roundedTrialCut T - T := by
      rw [cfc_sub trialStep id T hc continuousOn_id, cfc_id (R := ℝ) (a := T) hT, roundedTrialCut]
    rw [← he]
    refine norm_cfc_le (by linarith [norm_nonneg (T*T-T)]) ?_
    intro t ht
    have h := trialCut_defect_spectrum T hT hδ ht
    rw [show t*t-t = t*(t-1) by ring, abs_mul] at h
    rw [Real.norm_eq_abs]
    rcases hgap ht with hl | hh
    · rw [trialStep_zero hl, id_eq, zero_sub, abs_neg]
      have hm : (1/2 : ℝ) ≤ |t - 1| := by linarith [neg_le_abs (t-1)]
      nlinarith [mul_le_mul_of_nonneg_left hm (abs_nonneg t)]
    · rw [trialStep_one hh, id_eq, abs_sub_comm]
      have hm : (1/2 : ℝ) ≤ |t| := by linarith [le_abs_self t]
      nlinarith [mul_le_mul_of_nonneg_right hm (abs_nonneg (t-1))]

/-- The rounded band compression stays close to the uncompressed coarse cut. -/
theorem roundedTrialCut_near_projection (T P : Op H) (hT : IsSelfAdjoint T)
    (hP : CellFrame.IsProjection P) (hTnorm : ‖T‖ ≤ 1) (hPnorm : ‖P‖ ≤ 1)
    {δ : ℝ} (hδ : ‖T - P‖ ≤ δ) (hsmall : δ < 1/16) :
    CellFrame.IsProjection (roundedTrialCut T) ∧ ‖roundedTrialCut T - P‖ ≤ 7 * δ := by
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hdef : ‖T*T - T‖ ≤ 3 * δ := by
    calc
      _ = ‖(T-P)*T + P*(T-P) - (T-P)‖ := by
        congr 1
        calc
          _ = T*T - T + P - P*P := by rw [hP.2]; abel
          _ = _ := by noncomm_ring
      _ ≤ ‖(T-P)*T + P*(T-P)‖ + ‖T-P‖ := norm_sub_le _ _
      _ ≤ (‖(T-P)*T‖ + ‖P*(T-P)‖) + ‖T-P‖ :=
        add_le_add_left (norm_add_le _ _) _
      _ ≤ (δ * 1 + 1 * δ) + δ := by
        gcongr
        · exact (norm_mul_le _ _).trans (mul_le_mul hδ hTnorm (norm_nonneg _) hδ₀)
        · exact (norm_mul_le _ _).trans (mul_le_mul hPnorm hδ (norm_nonneg _) zero_le_one)
      _ = _ := by ring
  obtain ⟨hR, he⟩ := roundedTrialCut_projection T hT hdef (by linarith)
  refine ⟨hR, ?_⟩
  calc
    _ = ‖(roundedTrialCut T - T) + (T-P)‖ := by congr 1; abel
    _ ≤ ‖roundedTrialCut T - T‖ + ‖T-P‖ := norm_add_le _ _
    _ ≤ _ := by linarith

private theorem roundedTrialCut_factors (T : Op H) (hT : IsSelfAdjoint T) :
    ∃ (F G : Op H), roundedTrialCut T = F*T ∧ roundedTrialCut T - 1 = G*(T-1) := by
  let f (t : ℝ) := trialStep t / max t (1/4)
  let g (t : ℝ) := (trialStep t - 1) / min (t - 1) (-1/4)
  have hf : Continuous f := trialStep_continuous.div (continuous_id.max continuous_const)
    (fun _ => (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne')
  have hg : Continuous g := (trialStep_continuous.sub continuous_const).div
    ((continuous_id.sub continuous_const).min continuous_const)
    (fun _ => (lt_of_le_of_lt (min_le_right _ _) (by norm_num)).ne)
  have hf' : trialStep = fun t => f t * id t := by
    funext t
    rcases le_or_gt t (1/4) with h | h
    · simp [f, trialStep_zero h]
    · dsimp only [f, id]
      rw [max_eq_left h.le, div_mul_cancel₀ _ (by linarith)]
  have hg' : (fun t : ℝ => trialStep t - 1) = fun t => g t * (id t - 1) := by
    funext t
    rcases le_or_gt t (3/4) with h | h
    · have hm : t - 1 ≤ -1/4 := by linarith
      dsimp only [g, id]
      rw [min_eq_left hm, div_mul_cancel₀ _ (by linarith)]
    · simp [g, trialStep_one h.le]
  let k (t : ℝ) := id t - (fun _ : ℝ => 1) t
  have hk : Continuous k := continuous_id.sub continuous_const
  have hkfc : cfc k T = T-1 := by
    change cfc (fun t : ℝ => id t - (fun _ : ℝ => 1) t) T = _
    rw [cfc_sub id (fun _ : ℝ => 1) T, cfc_id (R := ℝ) (a := T) hT, cfc_const_one (R := ℝ) T]
  have hG : roundedTrialCut T - 1 = cfc g T * (T-1) := by
    calc
      _ = cfc (fun t => g t * k t) T := by
        rw [roundedTrialCut, ← cfc_const_one (R := ℝ) T,
          ← cfc_sub trialStep (fun _ : ℝ => 1) T trialStep_continuous.continuousOn continuousOn_const, hg']
      _ = cfc g T * cfc k T := cfc_mul g k T hg.continuousOn hk.continuousOn
      _ = _ := by rw [hkfc]
  refine ⟨cfc f T, cfc g T, ?_, hG⟩
  rw [roundedTrialCut, hf', cfc_mul f id T hf.continuousOn continuousOn_id,
    cfc_id (R := ℝ) (a := T) hT]

/-- Rounding fixes every exact unit column and kills every exact zero
column of the compression. These identities preserve strict block support. -/
theorem roundedTrialCut_exact_columns (T P Q : Op H) (hT : IsSelfAdjoint T)
    (hP : T*P = P) (hQ : T*Q = 0) :
    roundedTrialCut T * P = P ∧ roundedTrialCut T * Q = 0 := by
  obtain ⟨F,G,hF,hG⟩ := roundedTrialCut_factors T hT
  constructor
  · have hz : (roundedTrialCut T - 1)*P = 0 := by
      rw [hG, mul_assoc, sub_mul, one_mul, hP, sub_self, mul_zero]
    rwa [sub_mul, one_mul, sub_eq_zero] at hz
  · rw [hF, mul_assoc, hQ, mul_zero]

/-- Continuous rounding preserves a strongly convergent free end when
the limit is a free-invariant orthogonal projection. -/
theorem roundedTrialCut_free_tendsto {c : Constants} (x : Realized c)
    (T P : Op x.H) (hT : IsSelfAdjoint T) (hP : CellFrame.IsProjection P)
    (hfree : ∀ t, Commute P (x.F.free t)) (out : Bool)
    (hlim : ∀ v, Tendsto (fun t => delayFreeConjugate x T t v) (times out) (𝓝 (P v)))
    (v : x.H.E) :
    Tendsto (fun t => delayFreeConjugate x (roundedTrialCut T) t v) (times out) (𝓝 (P v)) := by
  obtain ⟨F,G,hF,hG⟩ := roundedTrialCut_factors T hT
  have hPV : P (P v) = P v := DFunLike.congr_fun hP.2 v
  have hcanon (t : ℝ) (u : x.H.E) :
      delayFreeConjugate x P t u = P u := by
    have he := DFunLike.congr_fun (hfree t).eq u
    change P (x.F.free t u) = x.F.free t (P u) at he
    rw [delayFreeConjugate_apply, he]
    simpa only [neg_neg] using delay_free_cancel x (-t) (P u)
  have hdiff (u : x.H.E) :
      Tendsto (fun t => ‖(T-P) (x.F.free t u)‖) (times out) (𝓝 0) := by
    have h := ((hlim u).sub (tendsto_const_nhds (x := P u))).norm
    rw [sub_self, norm_zero] at h
    refine h.congr fun t => ?_
    rw [← hcanon t u, delayFreeConjugate_apply, delayFreeConjugate_apply, ← map_sub,
      free_norm, sub_apply]
  have hleft (t : ℝ) : P (x.F.free t (P v)) = x.F.free t (P v) := by
    have he := DFunLike.congr_fun (hfree t).eq (P v)
    change P (x.F.free t (P v)) = x.F.free t (P (P v)) at he
    rwa [hPV] at he
  have hright (t : ℝ) : P (x.F.free t (v-P v)) = 0 := by
    have he := DFunLike.congr_fun (hfree t).eq (v-P v)
    change P (x.F.free t (v-P v)) = x.F.free t (P (v-P v)) at he
    rw [he, P.map_sub, hPV, sub_self, map_zero]
  have he (t : ℝ) :
      ‖delayFreeConjugate x (roundedTrialCut T) t v - P v‖ ≤
        ‖G‖ * ‖(T-P) (x.F.free t (P v))‖ +
        ‖F‖ * ‖(T-P) (x.F.free t (v-P v))‖ := by
    let R := roundedTrialCut T
    let a := x.F.free t (P v)
    let b := x.F.free t (v-P v)
    have hv : a+b = x.F.free t v := by simp only [a,b, map_sub]; abel
    have h₁ : (R-1) a = G ((T-P) a) := by
      rw [hG, mul_apply_eq_comp, sub_apply, sub_apply, hleft t, one_apply_eq_self]
    have h₂ : R b = F ((T-P) b) := by
      change roundedTrialCut T b = _
      rw [hF, mul_apply_eq_comp, sub_apply, hright t, sub_zero]
    calc
      _ = ‖R (a+b) - a‖ := by
        have ha : x.F.free (-t) a = P v := by
          simpa only [a, neg_neg] using delay_free_cancel x (-t) (P v)
        rw [delayFreeConjugate_apply, ← ha, ← map_sub, free_norm, hv]
      _ = ‖(R-1) a + R b‖ := by rw [map_add, sub_apply, one_apply_eq_self]; congr 1; abel
      _ ≤ _ := by
        rw [h₁,h₂]
        exact (norm_add_le _ _).trans (add_le_add (G.le_opNorm _) (F.le_opNorm _))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) he
  simpa only [mul_zero, add_zero] using
    ((hdiff (P v)).const_mul ‖G‖).add ((hdiff (v-P v)).const_mul ‖F‖)

end QG.Scalar.Scattering
