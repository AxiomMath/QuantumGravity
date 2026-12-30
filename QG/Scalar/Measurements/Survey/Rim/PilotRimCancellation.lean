import QG.Scalar.Measurements.Survey.Apparatus.PilotRimPhaseComparison
import QG.Scalar.Fields.Peierls.WaitPhaseDensity
import QG.Canonical.Impulse
import Mathlib.Analysis.Calculus.Taylor

/-! Taylor cancellation on the literal rim switch interval, in the physical
amplitude norm. -/

noncomputable section
open Set MeasureTheory
open scoped Classical Interval

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical Canonical.Stations QG.Scalar.Fields
open ScalarModel.Stations (gridScale probeShape Record)
open QG.Scalar.Laboratory.PilotRimPhaseComparison (installed_rim_profile)

set_option autoImplicit false

private theorem normalizedMoment_zero {h : ℝ → ℝ} (hs : probeShape h)
    (m : ℕ) (hm : m < 48) : (∫ t in (0 : ℝ)..1, h t * t^m) = 0 := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro t ht
      have hz : h t = 0 := image_eq_zero_of_notMem_tsupport
        (fun hp => ht (Ioo_subset_Ioc_self (hs.2.1 hp)))
      simp [hz])]
  exact hs.2.2.2 m (by omega)

private theorem scaledMoment_zero {h : ℝ → ℝ} (hs : probeShape h) {s e : ℝ}
    (he : s < e) (m : ℕ) (hm : m < 48) :
    (∫ t in s..e, (h ((t-s)/(e-s))/(e-s)) * (t-s)^m) = 0 := by
  let τ := e-s
  have hτ : τ ≠ 0 := (sub_pos.mpr he).ne'
  let F (t : ℝ) := (h ((t-s)/τ)/τ) * (t-s)^m
  have ha := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) F τ s
  have hf : (fun t => F (s + τ*t)) = fun t => (τ^m/τ) * (h t * t^m) := by
    funext t
    simp only [F, add_sub_cancel_left, mul_div_cancel_left₀ _ hτ, mul_pow]
    ring
  rw [hf, intervalIntegral.integral_const_mul, normalizedMoment_zero hs m hm, mul_zero,
    smul_zero] at ha
  simpa [τ, F] using ha.symm

private theorem scaledAbs_integral (h : ℝ → ℝ) {s e : ℝ} (he : s < e) :
    (∫ t in s..e, |h ((t-s)/(e-s))/(e-s)|) = ∫ t in (0 : ℝ)..1, |h t| := by
  let τ := e-s
  have hτ : 0 < τ := sub_pos.mpr he
  let F (t : ℝ) := |h ((t-s)/τ)/τ|
  have ha := intervalIntegral.smul_integral_comp_add_mul (a := (0 : ℝ)) (b := 1) F τ s
  have hf : (fun t => F (s + τ*t)) = fun t => |h t| / τ := by
    funext t
    simp [F, mul_div_cancel_left₀ _ hτ.ne', abs_div, abs_of_pos hτ]
  rw [hf, intervalIntegral.integral_div, smul_eq_mul, ← mul_div_assoc, mul_div_cancel_left₀ _ hτ.ne'] at ha
  simpa [τ, F] using ha.symm

private theorem taylorWeighted_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {h₀ p : ℝ → ℝ} (hs : probeShape h₀) {s e : ℝ}
    (he : s < e) (hp : p = fun t => h₀ ((t-s)/(e-s))/(e-s)) (f : ℝ → E) :
    (∫ t in s..e, p t • taylorWithinEval f 47 (Icc s e) s t) = 0 := by
  let v (m : ℕ) : E := (m.factorial : ℝ)⁻¹ • iteratedDerivWithin m f (Icc s e) s
  have hc : Continuous p := by
    rw [hp]
    exact ((hs.1 0).continuous.comp (by fun_prop)).div_const _
  have hpoint (t : ℝ) : p t • taylorWithinEval f 47 (Icc s e) s t =
      ∑ m ∈ Finset.range 48, (p t * (t-s)^m) • v m := by
    rw [taylor_within_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m _ => by simp only [v, smul_smul]; ring_nf
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro m hm
    rw [intervalIntegral.integral_smul_const, hp, scaledMoment_zero hs he m (Finset.mem_range.mp hm),
      zero_smul]
  · intro m _
    exact ((hc.mul ((continuous_id.sub continuous_const).pow m)).smul
      continuous_const).intervalIntegrable _ _

/-- The signed pulse pairs to zero with the degree-47 Taylor polynomial.
The stated bound is in the ambient norm and uses Lebesgue time measure. -/
theorem pilotRimCancellation_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {h₀ p : ℝ → ℝ} (hs : probeShape h₀) {s e A : ℝ}
    (he : s < e) (hp : p = fun t => h₀ ((t-s)/(e-s))/(e-s)) (f : ℝ → E)
    (hReg : ContDiffOn ℝ 48 f (Icc s e)) (hA : 0 ≤ A)
    (hDer : ∀ t ∈ Icc s e, ‖iteratedDerivWithin 48 f (Icc s e) t‖ ≤ A) :
    ‖∫ t in s..e, p t • f t‖ ≤
      (A * (e-s)^48 / (47 : ℕ).factorial) * (∫ t in (0 : ℝ)..1, |h₀ t|) := by
  let pol := fun t => taylorWithinEval f 47 (Icc s e) s t
  let g := fun t => p t • (f t - pol t)
  let B := A * (e-s)^48 / (47 : ℕ).factorial
  have hc : Continuous p := by
    rw [hp]
    exact ((hs.1 0).continuous.comp (by fun_prop)).div_const _
  have hpol : Continuous pol := by
    unfold pol
    simp_rw [taylor_within_apply]
    refine continuous_finsetSum _ fun m _ => ?_
    exact (continuous_const.mul ((continuous_id.sub continuous_const).pow m)).smul continuous_const
  have hpolf : IntervalIntegrable (fun t => p t • pol t) volume s e :=
    (hc.smul hpol).intervalIntegrable _ _
  have hpf : IntervalIntegrable (fun t => p t • f t) volume s e :=
    (hc.continuousOn.smul hReg.continuousOn).intervalIntegrable_of_Icc he.le
  have hg : IntervalIntegrable g volume s e := by
    simpa only [g, smul_sub] using hpf.sub hpolf
  have hInt : (∫ t in s..e, p t • f t) = ∫ t in s..e, g t := by
    simp only [g, smul_sub, intervalIntegral.integral_sub hpf hpolf, pol,
      taylorWeighted_zero hs he hp f, sub_zero]
  rw [hInt]
  calc
    _ ≤ ∫ t in s..e, ‖g t‖ := intervalIntegral.norm_integral_le_integral_norm he.le
    _ ≤ ∫ t in s..e, B * |p t| := by
      refine intervalIntegral.integral_mono_on he.le hg.norm
        ((continuous_const.mul hc.abs).intervalIntegrable _ _) fun t ht => ?_
      have h := taylor_mean_remainder_bound (n := 47) he.le hReg ht hDer
      have hpower : (t-s)^48 ≤ (e-s)^48 :=
        pow_le_pow_left₀ (sub_nonneg.mpr ht.1) (sub_le_sub_right ht.2 _) _
      have hB : ‖f t - pol t‖ ≤ B := h.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpower hA) (by positivity))
      dsimp only [g]
      rw [norm_smul, Real.norm_eq_abs, mul_comm B]
      exact mul_le_mul_of_nonneg_left hB (abs_nonneg _)
    _ = _ := by rw [intervalIntegral.integral_const_mul, hp, scaledAbs_integral h₀ he]

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}

/-- The canonical impulse of the actual installed stationary command, on
the physical screen. The regularity and derivative bound are on its exact
returned amplitude and its exact switch interval. -/
theorem pilotRimCancellation_impulse (T : PilotPlan w P N L C) (S : History → Tangent)
    (β : Param) (i : Fin 6) (hi : i.val < 2) (r : Record) {M : ℝ} (hM : 0 ≤ M) :
    let a := T.arms i r
    let g := returnedAxis S P a β
    let f := fun t => ampLp (g t)
    (∀ t, Amplitude (g t)) →
    ContDiffOn ℝ 48 f (Icc a.start a.stop) →
    (∀ t ∈ Icc a.start a.stop,
      ‖iteratedDerivWithin 48 f (Icc a.start a.stop) t‖ ≤ M * (T.K i)^48) →
    impulseBound g a.h
      ((M * (T.design.rimX (decide (i ≠ 0)))^48 / (47 : ℕ).factorial) *
        (∫ t in (0 : ℝ)..1, |T.h₀ t|) * (gridScale N)^48) := by
  let a := T.arms i r
  let g := returnedAxis S P a β
  let f := fun t => ampLp (g t)
  dsimp only
  intro hG hReg hDer
  obtain ⟨hp, hscale⟩ := installed_rim_profile (T := T) i hi r
  have hA : 0 ≤ M * (T.K i)^48 := by positivity
  have hnorm := pilotRimCancellation_interval T.shape a.forward hp f hReg hA hDer
  have hcoeff : M * (T.K i)^48 * (a.stop-a.start)^48 =
      M * (T.design.rimX (decide (i ≠ 0)) * gridScale N)^48 := by
    rw [mul_assoc, ← mul_pow, hscale]
  rw [hcoeff, mul_pow] at hnorm
  let F : ℝ → RealFrameAmbient := fun t => a.h t • f t
  have hF : ContinuousOn F (Icc a.start a.stop) :=
    (a.valid.1 0).continuous.continuousOn.smul hReg.continuousOn
  have hInt : IntervalIntegrable F volume a.start a.stop :=
    hF.intervalIntegrable_of_Icc a.forward.le
  have hout (t : ℝ) (ht : t ∉ Ioc a.start a.stop) : F t = 0 := by
    have hs : T.h₀ ((t-a.start)/(a.stop-a.start)) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      obtain ⟨hl, hu⟩ := T.shape.2.1 hm
      have hτ := sub_pos.mpr a.forward
      exact ht ⟨by linarith [(lt_div_iff₀ hτ).mp hl], by linarith [(div_lt_iff₀ hτ).mp hu]⟩
    have hp' : a.h t = 0 := by
      have ht' := congrFun hp t
      change a.h t = T.h₀ ((t-a.start)/(a.stop-a.start))/(a.stop-a.start) at ht'
      rw [ht', hs, zero_div]
    simp [F, hp']
  have hWhole : Integrable F volume := hInt.1.integrable_of_forall_notMem_eq_zero hout
  have hEq : (∫ t, F t) = ∫ t in a.start..a.stop, F t := by
    rw [intervalIntegral.integral_of_le a.forward.le,
      setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  let FS (t : ℝ) : screenSpace := ⟨F t, screenSpace.smul_mem _ (ampLp_mem_screenSpace (hG t))⟩
  have hFS : ContinuousOn FS (Icc a.start a.stop) := by
    rw [continuousOn_iff_continuous_domRestrict] at hF ⊢
    exact hF.subtype_mk _
  let u : screenSpace := ∫ t in a.start..a.stop, FS t
  have hu : (u : RealFrameAmbient) = ∫ t in a.start..a.stop, F t :=
    (screenSpace.subtypeL.intervalIntegral_comp_comm (hFS.intervalIntegrable_of_Icc a.forward.le)).symm
  have hRep := screen_rep u
  have hRepr := screen_valid u
  have hSMul : F = fun t => (a.h t : ℂ) • f t := by
    funext t
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  rw [hSMul] at hWhole
  refine ⟨hG, hWhole, frameRep u, hRepr, ?_, ?_⟩
  · rw [hRep, hu, ← hEq, hSMul]
  · rw [← ampLp_norm hRepr, hRep, hu]
    exact hnorm.trans_eq (by ring)

end QG.Scalar.Measurements.Stations
