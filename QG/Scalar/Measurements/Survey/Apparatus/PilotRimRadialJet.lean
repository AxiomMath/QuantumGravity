import QG.Scalar.Measurements.Survey.Apparatus.PilotRimGeneralExpansion
import Mathlib.Algebra.Ring.GeomSum
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedDiamond

/-! The observation-radius derivative of the stationary Newton shell and
the value and radius jets of the actual incoming speed on the seed slice. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Interval

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

set_option maxHeartbeats 1200000

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Scalar.Geometry
open QG.Canonical.BH.FractionSymbol

local notation "Profile" R => C(Icc (0 : ℝ) R, ℝ)

private theorem rimShellIntegral_hasDerivAt {R r : ℝ} (hR : 0 ≤ R)
    (hr : r ∈ Ioo 0 R) (u : Profile R) :
    HasDerivAt (fun t : ℝ => ∫ s in Icc (0 : ℝ) R, rimShellKernel t s * u (projIcc 0 R hR s))
      (-(∫ s in (0 : ℝ)..r, s ^ 2 * u (projIcc 0 R hR s)) / r ^ 2) r := by
  let f (s : ℝ) := u (projIcc 0 R hR s)
  let M (t : ℝ) := ∫ s in (0 : ℝ)..t, s ^ 2 * f s
  let J (t : ℝ) := ∫ s in (0 : ℝ)..t, s * f s
  have hf : Continuous f := u.continuous.comp continuous_projIcc
  have hM : Continuous (fun s => s ^ 2 * f s) := (continuous_id.pow 2).mul hf
  have hJ : Continuous (fun s => s * f s) := continuous_id.mul hf
  have hMd : HasDerivAt M (r ^ 2 * f r) r :=
    intervalIntegral.integral_hasDerivAt_right (hM.intervalIntegrable _ _)
      hM.aestronglyMeasurable.stronglyMeasurableAtFilter hM.continuousAt
  have hJd : HasDerivAt J (r * f r) r :=
    intervalIntegral.integral_hasDerivAt_right (hJ.intervalIntegrable _ _)
      hJ.aestronglyMeasurable.stronglyMeasurableAtFilter hJ.continuousAt
  have he : (fun t => ∫ s in Icc (0 : ℝ) R, rimShellKernel t s * f s) =ᶠ[𝓝 r]
      (fun t => M t / t + (J R - J t)) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
    have hC : Continuous (fun s => rimShellKernel t s * f s) :=
      (rimShellKernel_continuous.comp (continuous_const.prodMk continuous_id)).mul hf
    have hInner : (∫ s in (0 : ℝ)..t, rimShellKernel t s * f s) = M t / t := by
      change _ = (∫ s in (0 : ℝ)..t, s ^ 2 * f s) / t
      rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le,
        div_eq_inv_mul, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      dsimp only
      rw [rimShellKernel, abs_of_pos ht.1, abs_of_nonneg hs.1.le, max_eq_left hs.2]
      ring
    have hOuter : (∫ s in t..R, rimShellKernel t s * f s) = J R - J t := by
      have hAdjacent : J t + (∫ s in t..R, s * f s) = J R :=
        intervalIntegral.integral_add_adjacent_intervals
          (hJ.intervalIntegrable 0 t) (hJ.intervalIntegrable t R)
      rw [← hAdjacent, add_sub_cancel_left, intervalIntegral.integral_of_le ht.2.le,
        intervalIntegral.integral_of_le ht.2.le]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      dsimp only
      have hsPos : 0 < s := ht.1.trans hs.1
      rw [rimShellKernel, abs_of_pos ht.1, abs_of_pos hsPos, max_eq_right hs.1.le,
        pow_two, mul_div_cancel_right₀ _ hsPos.ne']
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hC.intervalIntegrable 0 t) (hC.intervalIntegrable t R), hInner, hOuter]
  have hd := (hMd.div (hasDerivAt_id' r) hr.1.ne').add (hJd.const_sub (J R))
  refine (hd.congr_of_eventuallyEq he).congr_deriv ?_
  change (r^2 * f r * r - M r * 1) / r^2 + -(r * f r) = -M r / r^2
  field_simp [hr.1.ne']
  ring

/-- The radial derivative of the literal shell transform as a bounded
linear reading on a fixed positive compact collar. -/
def rimNewtonRadialOperator {R a b : ℝ} (hR : 0 ≤ R) (ha : 0 < a) :
    (Profile R) →L[ℝ] C(Icc a b, ℝ) := by
  let f (u : Profile R) (r : ℝ) := -(∫ s in (0 : ℝ)..r, s ^ 2 * u (projIcc 0 R hR s)) / r ^ 2
  have hWeight (u : Profile R) : Continuous (fun s => s ^ 2 * u (projIcc 0 R hR s)) :=
    (continuous_id.pow 2).mul (u.continuous.comp continuous_projIcc)
  have hCont (u : Profile R) : Continuous (fun r : Icc a b => f u r) := by
    have hm := (intervalIntegral.differentiable_integral_of_continuous (a := (0 : ℝ))
      (hWeight u)).continuous
    exact (hm.comp continuous_subtype_val).neg.div
      (continuous_subtype_val.pow 2) (fun r => pow_ne_zero _ (ha.trans_le r.2.1).ne')
  let T : (Profile R) →ₗ[ℝ] C(Icc a b, ℝ) :=
    { toFun := fun u => ⟨fun r => f u r, hCont u⟩
      map_add' := by
        intro u v
        ext r
        change f (u+v) r = f u r + f v r
        simp only [f, ContinuousMap.add_apply, mul_add,
          intervalIntegral.integral_add ((hWeight u).intervalIntegrable _ _)
            ((hWeight v).intervalIntegrable _ _), neg_add, add_div]
      map_smul' := by
        intro c u
        ext r
        change f (c • u) r = c * f u r
        simp only [f, ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm (_ ^ 2) c,
          intervalIntegral.integral_const_mul, ← mul_neg, mul_div_assoc] }
  refine T.mkContinuous (max b 0) fun u =>
    (ContinuousMap.norm_le _ (mul_nonneg (le_max_right b 0) (norm_nonneg u))).mpr fun r => ?_
  have hr : 0 < (r : ℝ) := ha.trans_le r.2.1
  have hInt : ‖∫ s in (0 : ℝ)..(r : ℝ), s ^ 2 * u (projIcc 0 R hR s)‖ ≤
      ((r : ℝ) ^ 2 * ‖u‖) * (r : ℝ) := by
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := (r : ℝ)) (C := (r : ℝ) ^ 2 * ‖u‖)
      (f := fun s => s ^ 2 * u (projIcc 0 R hR s)) (by
        intro s hs
        rw [uIoc_of_le hr.le] at hs
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul (pow_le_pow_left₀ hs.1.le hs.2 _)
          (u.norm_coe_le_norm _) (norm_nonneg _) (sq_nonneg _))
    simpa only [sub_zero, abs_of_nonneg hr.le] using hi
  change ‖f u r‖ ≤ max b 0 * ‖u‖
  dsimp only [f]
  rw [norm_div, norm_neg, Real.norm_of_nonneg (sq_nonneg _),
    div_le_iff₀ (sq_pos_of_pos hr)]
  refine hInt.trans ?_
  calc
    _ = (r : ℝ) * ‖u‖ * (r : ℝ)^2 := by ring
    _ ≤ max b 0 * ‖u‖ * (r : ℝ)^2 := by gcongr; exact r.2.2.trans (le_max_left _ _)

theorem rimNewtonRadialOperator_apply {R a b : ℝ} (hR : 0 ≤ R) (ha : 0 < a)
    (u : Profile R) (r : Icc a b) :
    rimNewtonRadialOperator hR ha u r =
      -(∫ s in (0 : ℝ)..(r : ℝ), s ^ 2 * u (projIcc 0 R hR s)) / (r : ℝ)^2 :=
  rfl

theorem rimNewtonRadialOperator_hasDerivAt {R a b : ℝ} (hR : 0 ≤ R) (ha : 0 < a)
    (hb : b < R) (u : Profile R) (r : Icc a b) :
    HasDerivAt (fun t : ℝ => ∫ s in Icc (0 : ℝ) R, rimShellKernel t s * u (projIcc 0 R hR s))
      (rimNewtonRadialOperator hR ha u r) (r : ℝ) :=
  rimShellIntegral_hasDerivAt hR ⟨ha.trans_le r.2.1, r.2.2.trans_lt hb⟩ u

/-- The signed compact model agrees with the physical solution at small
positive strengths. The two source terms and the solution may therefore
be differentiated in the original strength and shape parameters. -/
private theorem rimShell_smoothModel {R c : ℝ}
    (N : (Profile R) →L[ℝ] Profile R) (F : ℝ → Profile R)
    (hF : ContDiffAt ℝ ∞ F c) (u Ψ L : Param → Profile R)
    (hNear : Tendsto u (𝓝[{p : Param | 0 < p.1}] (0,c)) (𝓝 1))
    (hEq : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] (0,c),
      u p * Ψ p = 1 ∧ Ψ p = 1 + p.1 • N (F p.2 * u p^7) ∧
      L p = 1 - (7*p.1) • N (F p.2 * u p^8 * L p)) :
    ∃ U P V : Param → Profile R,
      ContDiffAt ℝ 1 U (0,c) ∧ ContDiffAt ℝ 1 P (0,c) ∧ ContDiffAt ℝ 1 V (0,c) ∧
      (∀ᶠ p in 𝓝 ((0,c) : Param),
        U p * P p = 1 ∧ P p = 1 + p.1 • N (F p.2 * U p^7) ∧
        V p = 1 - (7*p.1) • N (F p.2 * U p^8 * V p)) ∧
      ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] (0,c),
        u p = U p ∧ Ψ p = P p ∧ L p = V p := by
  obtain ⟨U,P,_,_,hU,hP,_,hModel,hUnique⟩ := rimConformalExpansion N F hF
  have hP₁ : ContDiffAt ℝ 1 P (0,c) := hP.of_le (by simp)
  have hU₁ : ContDiffAt ℝ 1 U (0,c) := hU.of_le (by simp)
  let V (p : Param) := P p - (8*p.1) • rimStrengthDerivative P p
  have hDP : ContDiffAt ℝ 1 (rimStrengthDerivative P) (0,c) :=
    ((hP.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiffAt_const
  have hV : ContDiffAt ℝ 1 V (0,c) := by unfold V; fun_prop
  have hLapse := rimLapseProduct_of_conformal N F U P hU₁ hP₁
    (hModel.mono fun _ hp => ⟨hp.1,hp.2.1⟩)
  have hFc : ContinuousAt (fun p : Param => F p.2) (0,c) :=
    hF.continuousAt.comp continuous_snd.continuousAt
  have hUc := hU.continuousAt
  have hCont : ContinuousAt (fun p : Param => ‖7*p.1‖ * (‖N‖ * ‖F p.2 * U p^8‖)) (0,c) := by
    fun_prop
  have hSmall : ∀ᶠ p : Param in 𝓝 (0,c), ‖7*p.1‖ * (‖N‖ * ‖F p.2 * U p^8‖) < 1 :=
    hCont.tendsto.eventually_lt_const (by simp)
  have hId : Tendsto (fun p : Param => p)
      (𝓝[{p : Param | 0 < p.1}] (0,c)) (𝓝 (0,c)) := nhdsWithin_le_nhds
  have hNear' := (hId.prodMk_nhds hNear).eventually hUnique
  refine ⟨U,P,V,hU₁,hP₁,hV,?_,?_⟩
  · filter_upwards [hModel,hLapse] with p hP' hL'
    exact ⟨hP'.2.1,hP'.1,hL'⟩
  · filter_upwards [hNear',hEq,hId.eventually hModel,hId.eventually hLapse,
      hId.eventually hSmall] with p hUni hp hP' hL' hSm
    have hu : U p = u p := hUni.mp (hp.2.1 ▸ hp.1)
    have hΨ : Ψ p = P p := by rw [hp.2.1,hP'.1,hu]
    have hL := rimLapseProduct_unique N hSm (by simpa only [hu] using hp.2.2) hL'
    exact ⟨hu.symm,hΨ,hL⟩

private theorem rimPower_firstCorrection {R : ℝ} {u v : Profile R} {s : ℝ}
    (hu : u = 1 + s • v) (n : ℕ) :
    u^n = 1 + s • (v * ∑ i ∈ Finset.range n, u^i) := by
  have h := mul_geom_sum u n
  rw [show u - 1 = s • v by rw [hu, add_sub_cancel_left], smul_mul_assoc] at h
  rw [h, add_sub_cancel]

/-- The speed and its radial derivative have the same exact first-order
strength expansion, with C¹ quadratic remainders in both parameters. -/
private theorem rimSpeed_expansion {R a b d c : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbd : b ≤ d) (hd : d < R)
    (F : ℝ → Profile R) (hF : ContDiffAt ℝ ∞ F c) (u Ψ L : Param → Profile R)
    (hNear : Tendsto u (𝓝[{p : Param | 0 < p.1}] (0,c)) (𝓝 1))
    (hEq : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] (0,c),
      let N := rimNewtonOperator (show 0 ≤ R from (ha.trans_le hab).le.trans (hbd.trans hd.le))
      u p * Ψ p = 1 ∧ Ψ p = 1 + p.1 • N (F p.2 * u p^7) ∧
      L p = 1 - (7*p.1) • N (F p.2 * u p^8 * L p)) :
    let b₀ : Icc (0 : ℝ) R := ⟨b,(ha.trans_le hab).le,hbd.trans hd.le⟩
    let b₁ : Icc a d := ⟨b,hab,hbd⟩
    let N := rimNewtonOperator (show 0 ≤ R from b₀.2.1.trans (hbd.trans hd.le))
    let D := rimNewtonRadialOperator (show 0 ≤ R from b₀.2.1.trans (hbd.trans hd.le)) ha
    let speed := fun (p : Param) (r : ℝ) =>
      L p (projIcc 0 R (show 0 ≤ R from b₀.2.1.trans (hbd.trans hd.le)) r) /
        (Ψ p (projIcc 0 R (show 0 ≤ R from b₀.2.1.trans (hbd.trans hd.le)) r))^3
    ∃ E T : Param → ℝ, ContDiffAt ℝ 1 E (0,c) ∧ ContDiffAt ℝ 1 T (0,c) ∧
      ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] (0,c),
        speed p b = 1 + (-10) * p.1 * N (F p.2) b₀ + p.1^2 * E p ∧
        HasDerivAt (speed p) ((-10) * p.1 * D (F p.2) b₁ + p.1^2 * T p) b := by
  intro b₀ b₁ N D speed
  have hR : 0 ≤ R := b₀.2.1.trans (hbd.trans hd.le)
  obtain ⟨U,P,V,hU,_,hV₁,hModel,hActual⟩ := rimShell_smoothModel N F hF u Ψ L hNear hEq
  let f (p : Param) := F p.2
  let h (p : Param) := -(U p * N (f p * U p^7))
  let k (p : Param) := (-7 : ℝ) • N (f p * U p^8 * V p)
  let j (n : ℕ) (p : Param) := h p * ∑ i ∈ Finset.range n, U p^i
  let f₇ (p : Param) := f p * j 7 p
  let f₈ (p : Param) := f p * (j 8 p * V p + k p)
  have hf : ContDiffAt ℝ 1 f (0,c) := (hF.of_le (by simp)).comp _ contDiffAt_snd
  have hh : ContDiffAt ℝ 1 h (0,c) := by unfold h; fun_prop
  have hk : ContDiffAt ℝ 1 k (0,c) := by unfold k; fun_prop
  have hj (n : ℕ) : ContDiffAt ℝ 1 (j n) (0,c) := by
    unfold j
    exact hh.mul (ContDiffAt.sum fun i _ => hU.pow i)
  have hf₇ : ContDiffAt ℝ 1 f₇ (0,c) := by unfold f₇; fun_prop
  have hf₈ : ContDiffAt ℝ 1 f₈ (0,c) := by unfold f₈; fun_prop
  let ev : (Profile R) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ b₀
  let dr : (Profile R) →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ b₁).comp D
  let A (p : Param) := ev (N (f p))
  let B (p : Param) := dr (f p)
  let U₂ (p : Param) := -(ev (N (f₇ p)) + ev (h p) * ev (N (f p * U p^7)))
  let E (p : Param) := -7 * ev (N (f₈ p)) + 3 * U₂ p +
    (ev (h p))^2 * (3 + p.1 * ev (h p)) + ev (k p) * ev (j 3 p)
  let T (p : Param) :=
    -7 * (dr (f₈ p) * (ev (U p))^3 + B p * ev (j 3 p)) -
      3 * (dr (f₇ p) * ev (V p) * (ev (U p))^4 +
        B p * (ev (k p) * (ev (U p))^4 + ev (j 4 p)))
  have hB : ContDiffAt ℝ 1 B (0,c) := by unfold B; fun_prop
  have hU₂ : ContDiffAt ℝ 1 U₂ (0,c) := by unfold U₂; fun_prop
  refine ⟨E,T,by unfold E; fun_prop,by unfold T; fun_prop,?_⟩
  have hId : Tendsto (fun p : Param => p)
      (𝓝[{p : Param | 0 < p.1}] (0,c)) (𝓝 (0,c)) := nhdsWithin_le_nhds
  filter_upwards [hActual,hId.eventually hModel] with p ⟨hu,hΨ,hL⟩ ⟨hUP,hP,hV⟩
  have hUeq : U p = 1 + p.1 • h p := by
    rw [hP,mul_add,mul_one,mul_smul_comm] at hUP
    exact eq_sub_of_add_eq hUP |>.trans (by simp [h,f,sub_eq_add_neg])
  have hVeq : V p = 1 + p.1 • k p := by
    rw [hV]
    simp [k,f,smul_smul,sub_eq_add_neg,mul_comm]
  have hPow (n : ℕ) : U p^n = 1 + p.1 • j n p := rimPower_firstCorrection hUeq n
  have hSrc₇ : f p * U p^7 = f p + p.1 • f₇ p := by
    rw [hPow,mul_add,mul_one,mul_smul_comm]
  have hSrc₈ : f p * U p^8 * V p = f p + p.1 • f₈ p := by
    calc
      _ = f p * (V p + p.1 • (j 8 p * V p)) := by
        rw [mul_assoc,hPow,add_mul,one_mul,smul_mul_assoc]
      _ = _ := by
        rw [show V p + p.1 • (j 8 p * V p) = 1 + p.1 • (j 8 p * V p + k p) by
          rw [hVeq,smul_add]
          abel]
        rw [mul_add,mul_one,mul_smul_comm]
  have hN₇ : ev (N (f p * U p^7)) = A p + p.1 * ev (N (f₇ p)) := by
    simp [hSrc₇,A,smul_eq_mul]
  have hN₈ : ev (N (f p * U p^8 * V p)) = A p + p.1 * ev (N (f₈ p)) := by
    simp [hSrc₈,A,smul_eq_mul]
  have hDr₇ : dr (f p * U p^7) = B p + p.1 * dr (f₇ p) := by
    simp [hSrc₇,B,smul_eq_mul]
  have hDr₈ : dr (f p * U p^8 * V p) = B p + p.1 * dr (f₈ p) := by
    simp [hSrc₈,B,smul_eq_mul]
  have hUval : ev (U p) = 1 + p.1 * ev (h p) := by
    exact congrArg ev hUeq |>.trans (by simp [ev,smul_eq_mul])
  have hVval : ev (V p) = 1 + p.1 * ev (k p) := by
    exact congrArg ev hVeq |>.trans (by simp [ev,smul_eq_mul])
  have hPowVal (n : ℕ) : (ev (U p))^n = 1 + p.1 * ev (j n p) := by
    simpa [ev,smul_eq_mul] using congrArg ev (hPow n)
  have hkval : ev (k p) = -7 * A p - 7 * p.1 * ev (N (f₈ p)) := by
    dsimp only [k]
    rw [map_smul,smul_eq_mul,hN₈]
    ring
  have hhval : ev (h p) = -A p + p.1 * U₂ p := by
    have he : ev (h p) = -(ev (U p) * ev (N (f p * U p^7))) := by
      simp [h,ev]
    rw [he,hUval]
    unfold U₂
    linear_combination -hN₇
  have hSpeedEq : speed p =ᶠ[𝓝 b] fun r =>
      let r₀ := projIcc 0 R hR r
      V p r₀ * (U p r₀)^3 := by
    apply Eventually.of_forall
    intro r
    let r₀ := projIcc 0 R hR r
    have hInv : U p r₀ * P p r₀ = 1 := by
      exact congrArg (fun g : Profile R => g r₀) hUP
    have hPne : P p r₀ ≠ 0 := right_ne_zero_of_mul_eq_one hInv
    have huInv : U p r₀ = (P p r₀)⁻¹ := by
      rw [← one_div,eq_div_iff hPne]
      exact hInv
    dsimp only [speed]
    rw [hL,hΨ,huInv,inv_pow,div_eq_mul_inv]
  constructor
  · rw [hSpeedEq.self_of_nhds]
    dsimp only
    rw [projIcc_of_mem hR b₀.2]
    change ev (V p) * (ev (U p))^3 = 1 + (-10) * p.1 * A p + p.1^2 * E p
    calc
      _ = (ev (U p))^3 + p.1 * ev (k p) * (ev (U p))^3 := by rw [hVval]; ring
      _ = (ev (U p))^3 + p.1 * ev (k p) * (1 + p.1 * ev (j 3 p)) := by
        rw [← hPowVal 3]
      _ = _ := by
        rw [hUval]
        unfold E
        linear_combination 3 * p.1 * hhval + p.1 * hkval
  · have hbOpen : b ∈ Ioo (0 : ℝ) R := ⟨ha.trans_le hab,hbd.trans_lt hd⟩
    have hShell (g : Profile R) :
        HasDerivAt (fun r => N g (projIcc 0 R hR r)) (dr g) b := by
      apply (rimNewtonRadialOperator_hasDerivAt hR ha hd g b₁).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hbOpen] with r hr
      rw [rimNewtonOperator_apply,projIcc_of_mem hR ⟨hr.1.le,hr.2.le⟩]
    have hPd : HasDerivAt (fun r => P p (projIcc 0 R hR r))
        (p.1 * dr (f p * U p^7)) b := by
      conv => enter [1,r]; rw [hP]
      exact ((hShell (f p * U p^7)).const_mul p.1).const_add 1
    have hVd : HasDerivAt (fun r => V p (projIcc 0 R hR r))
        (-(7*p.1) * dr (f p * U p^8 * V p)) b := by
      conv => enter [1,r]; rw [hV]
      simp only [ContinuousMap.sub_apply,ContinuousMap.one_apply,ContinuousMap.smul_apply,smul_eq_mul]
      simpa only [neg_mul] using ((hShell (f p * U p^8 * V p)).const_mul (7*p.1)).const_sub 1
    have hInv : ev (U p) * ev (P p) = 1 := by
      exact congrArg (fun g : Profile R => g b₀) hUP
    have hPne : ev (P p) ≠ 0 := right_ne_zero_of_mul_eq_one hInv
    have huInv : ev (U p) = (ev (P p))⁻¹ := by
      rw [← one_div,eq_div_iff hPne]
      exact hInv
    have hPb : P p (projIcc 0 R hR b) = ev (P p) := by rw [projIcc_of_mem hR b₀.2]; rfl
    have hUd : HasDerivAt (fun r => U p (projIcc 0 R hR r))
        (-(p.1 * dr (f p * U p^7)) * (ev (U p))^2) b := by
      have hInvEq : (fun r => U p (projIcc 0 R hR r)) =
          fun r => (P p (projIcc 0 R hR r))⁻¹ := by
        funext r
        have he : U p (projIcc 0 R hR r) * P p (projIcc 0 R hR r) = 1 :=
          congrArg (fun g : Profile R => g (projIcc 0 R hR r)) hUP
        rw [← one_div,eq_div_iff (right_ne_zero_of_mul_eq_one he)]
        exact he
      rw [hInvEq,huInv]
      have hDer := hPd.inv (hPb ▸ hPne)
      refine hDer.congr_deriv ?_
      rw [hPb,div_eq_mul_inv,inv_pow]
    have hUdV := (hVd.mul (hUd.pow 3)).congr_of_eventuallyEq hSpeedEq
    refine hUdV.congr_deriv ?_
    have hProj : projIcc 0 R hR b = b₀ := projIcc_of_mem hR b₀.2
    simp only [Pi.pow_apply,hProj]
    change _ + _ = (-10) * p.1 * B p + p.1^2 * T p
    calc
      _ = p.1 * (-7 * dr (f p * U p^8 * V p) * (ev (U p))^3 -
          3 * dr (f p * U p^7) * ev (V p) * (ev (U p))^4) := by
        simp only [ev,ContinuousMap.evalCLM_apply]
        ring
      _ = _ := by
        rw [hDr₇,hDr₈]
        unfold T
        linear_combination -7*p.1*B p * hPowVal 3 -
          3*p.1*B p * (ev (U p))^4 * hVval - 3*p.1*B p * hPowVal 4

/-- The zero-date incoming speed of the original stationary scalar data
and its first radial derivative have the literal leading Newton terms
on the positive side of the original strength coordinate. -/
theorem rimStationarySpeed_seed_expansion {κ : Constants} {χ : Test} (hχ : Completion χ)
    {R b c : ℝ} (hb : b ∈ Ioo (0 : ℝ) R) (hSupp : ∀ s > R, completionProfile χ s = 0)
    (z : Param → Label) (a : Param → Aux) (ψ : Param → ℝ → ℝ)
    (hActual : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      Seed κ χ p (z p) ∧ Energy.Stationary κ (energyData κ (z p)) 0 (a p) ∧
        (∀ x : Space3, (a p).1.1 x = ψ p ‖x‖ ^ 4 - 1) ∧
        (∀ x : Space3, 0 ≤ ψ p ‖x‖) ∧
        spatialMomentum κ (energyData κ (z p)) (a p) = 0) :
    let speed := fun (p : Param) (r : ℝ) => rimStationaryLapseAt (a p) r / (ψ p r)^2
    ∃ E T : Param → ℝ, ContDiffAt ℝ 1 E (0,c) ∧ ContDiffAt ℝ 1 T (0,c) ∧
      ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] (0,c),
        speed p b = 1 + (-10) * p.1 * radialNewton χ p.2 b + p.1^2 * E p ∧
        HasDerivAt (speed p)
          ((-10) * p.1 * deriv (radialNewton χ p.2) b + p.1^2 * T p) b := by
  classical
  intro speed
  have hR := (hb.1.trans hb.2).le
  let N := rimNewtonOperator hR
  let F := rimNewtonSource χ R
  let Good (p : Param) := 0 ≤ p.1 ∧ Seed κ χ p (z p) ∧
    Energy.Stationary κ (energyData κ (z p)) 0 (a p) ∧
    (∀ x : Space3, (a p).1.1 x = ψ p ‖x‖ ^ 4 - 1) ∧
    (∀ x : Space3, 0 ≤ ψ p ‖x‖) ∧ spatialMomentum κ (energyData κ (z p)) (a p) = 0
  have hProfiles (p : Param) : ∃ u Ψ L : Profile R, Good p →
      (∀ r, Ψ r = ψ p r) ∧ (∀ r, L r = rimStationaryLapseAt (a p) r * ψ p r) ∧
      ‖u‖ ≤ 1 ∧ u * Ψ = 1 ∧ Ψ = 1 + p.1 • N (F p.2 * u^7) ∧
      L = 1 - (7*p.1) • N (F p.2 * u^8 * L) := by
    by_cases h : Good p
    · obtain ⟨hp,hz,hStat,hConformal,hNonnegative,hMomentum⟩ := h
      obtain ⟨u,Ψ,L,hPayload⟩ :=
        rimStationary_seed_compactBoth hχ hz hp hStat hConformal hNonnegative hMomentum hR hSupp
      exact ⟨u,Ψ,L,fun _ => hPayload⟩
    · exact ⟨1,1,1,fun h' => (h h').elim⟩
  choose u Ψ L hProfiles using hProfiles
  have hGood : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param), Good p := by
    filter_upwards [hActual,self_mem_nhdsWithin] with p h hPos
    exact ⟨le_of_lt hPos,h⟩
  have hBoth := hGood.mono fun p hp => hProfiles p hp
  have hF := (rimNewtonSource_contDiff χ R).contDiffAt (x := c)
  have hLim := rimCompact_inverse_tendsto N hF.continuousAt
    (hBoth.mono fun _ h => ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩)
  have hbd : b ≤ (b + R)/2 := by linarith [hb.2]
  have hd : (b + R)/2 < R := by linarith [hb.2]
  obtain ⟨E,T,hE,hT,hExpansion⟩ := rimSpeed_expansion (half_pos hb.1)
    (half_lt_self hb.1).le hbd hd F hF u Ψ L hLim (hBoth.mono fun _ h => h.2.2.2)
  refine ⟨E,T,hE,hT,?_⟩
  filter_upwards [hBoth,hExpansion] with p hB hS
  let compactSpeed (r : ℝ) := L p (projIcc 0 R hR r) / (Ψ p (projIcc 0 R hR r))^3
  have hSpeed : speed p =ᶠ[𝓝 b] compactSpeed := by
    filter_upwards [isOpen_Ioo.mem_nhds hb] with r hr
    let r₀ : Icc (0 : ℝ) R := ⟨r,hr.1.le,hr.2.le⟩
    have hIn : u p r₀ * Ψ p r₀ = 1 :=
      congrArg (fun g : Profile R => g r₀) hB.2.2.2.1
    have hne : ψ p r ≠ 0 := hB.1 r₀ ▸ right_ne_zero_of_mul_eq_one hIn
    dsimp only [speed,compactSpeed]
    rw [projIcc_of_mem hR r₀.2,hB.1,hB.2.1]
    change (rimStationaryLapseAt (a p) r / (ψ p r)^2) =
      (rimStationaryLapseAt (a p) r * ψ p r) / (ψ p r)^3
    field_simp
  have hLeadRad :
      rimNewtonRadialOperator hR (half_pos hb.1) (F p.2) ⟨b,(half_lt_self hb.1).le,hbd⟩ =
        deriv (radialNewton χ p.2) b := by
    have hEq : (fun t => ∫ s in Icc (0 : ℝ) R,
        rimShellKernel t s * F p.2 (projIcc 0 R hR s)) =ᶠ[𝓝 b] radialNewton χ p.2 := by
      filter_upwards [isOpen_Ioo.mem_nhds hb] with r hr
      let r₀ : Icc (0 : ℝ) R := ⟨r,hr.1.le,hr.2.le⟩
      exact (rimNewtonOperator_apply hR (F p.2) r₀).symm.trans
        (rimNewtonOperator_first hR hSupp p.2 r₀)
    exact ((rimNewtonRadialOperator_hasDerivAt hR (half_pos hb.1) hd (F p.2)
      ⟨b,(half_lt_self hb.1).le,hbd⟩).congr_of_eventuallyEq hEq.symm).deriv.symm
  constructor
  · rw [hSpeed.self_of_nhds]
    exact hS.1.trans (by rw [rimNewtonOperator_first hR hSupp])
  · have hd := hS.2.congr_of_eventuallyEq hSpeed
    rw [hLeadRad] at hd
    exact hd

open QG.Geometry NativePilotAdmission
open PilotGrazingSelectedRimJet
open private rimSeed_energy_scalar from QG.Scalar.Measurements.Survey.Apparatus.PilotRimSeedBranch
open private norm_radialPoint_of_nonneg from QG.Scalar.Measurements.Survey.Apparatus.PilotRimLapseShell

/-- For the selected diamond's own radial ADM chart, the fixed-date speed
agrees as a radial germ with the stationary seed expression. -/
theorem rimDiamond_seed_speed_at_zero {κ : Constants} {x : Realized κ}
    {e : QG.Canonical.Background x} {b : ℝ} {z : Label} (D : QG.Canonical.Null.Diamond e b z)
    (A : PilotRadialADM D) {χ : Test} (hχ : Completion χ)
    {p : Param} (hz : Seed κ χ p z) (hp : 0 ≤ p.1) (hb : 0 < b) :
    let a := e.lift (energyData κ z)
    let ψ := rimSeedConformalAt a
    (fun r => A.lightSpeed (0,r) + A.shift (0,r)) =ᶠ[𝓝 b]
      fun r => rimStationaryLapseAt a r / (ψ r)^2 := by
  intro a ψ
  obtain ⟨hy,hStat,hInitial⟩ := rimDiamond_stationary_at_zero D
  obtain ⟨hConf,hNonneg,hMom,hShift⟩ :=
    rimSeed_stationary_radial e.stationaryBranch hχ hz hy hStat
  obtain ⟨hLapse,_,_,_,_⟩ := rimStationary_seed_shells hχ hz hp hStat hConf hNonneg hMom
  obtain ⟨hMetric,hPositive,_,_⟩ :=
    conformal_stationary_geometry hStat (rimSeed_energy_scalar hz) hConf hNonneg
  have hRegion : ∀ᶠ r : ℝ in 𝓝 b, ((0,r) : Param) ∈ A.region :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (A.open_region.mem_nhds A.rim_mem)
  filter_upwards [hRegion,lt_mem_nhds hb] with r hAr hr
  let y := radialPoint r
  have hRadius : ‖y‖ = r := norm_radialPoint_of_nonneg hr.le
  have hUnit : grazingUnitRadius y = axis 0 := by
    rw [grazingUnitRadius,hRadius]
    change r⁻¹ • (r • axis (0 : Axis)) = axis 0
    rw [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  have hRepr := A.metric 0 y (by simpa only [hRadius] using hAr) (hRadius ▸ hr)
  rw [hRadius,hUnit] at hRepr
  let H (v : ℝ) : Mat3 := v^4 • (1 : Mat3)
  have hH (v : ℝ) (hv : 0 < v) : (H v).PosDef := by
    have he : H v = Matrix.diagonal (fun _ : Axis => v^4) := by
      ext i j
      by_cases hij : i = j <;> simp [H,hij]
    rw [he,Matrix.posDef_diagonal_iff]
    exact fun _ => pow_pos hv _
  have hψ : 0 < ψ r := by simpa only [hRadius] using hPositive y
  have hN : 0 < rimStationaryLapseAt a r := by
    rw [← hRadius, ← hLapse y]
    exact (hStat.margins y).2.1
  have hFixed : D.g (0,y) = assemble (H (ψ r)) (rimStationaryLapseAt a r) 0 := by
    rw [hInitial y,liftMetric,hMetric,Energy.conformalMetric,hLapse,hRadius,hShift]
    rfl
  have hEq : assemble (H (A.ψ (0,r))) (A.lapse (0,r)) (fun i => A.shift (0,r) * axis 0 i) =
      assemble (H (ψ r)) (rimStationaryLapseAt a r) 0 := hRepr.symm.trans hFixed
  have hψA := A.ψ_pos _ hAr
  have hL := congrArg lapseOf hEq
  rw [Energy.lapseOf_assemble _ _ _ (hH _ hψA) (A.lapse_pos _ hAr),
    Energy.lapseOf_assemble _ _ _ (hH _ hψ) hN] at hL
  have hS := congrArg (fun g => shiftOf g 0) hEq
  change shiftOf (assemble (H (A.ψ (0,r))) (A.lapse (0,r)) _) 0 = _ at hS
  rw [Energy.shiftOf_assemble _ _ _ (hH _ hψA),
    Energy.shiftOf_assemble _ _ _ (hH _ hψ)] at hS
  have hS₀ : A.shift (0,r) = 0 := by simpa [axis] using hS
  have hBlock := congrArg (fun g => spatialBlock g 0 0) hEq
  change (spatialBlock (assemble (H (A.ψ (0,r))) (A.lapse (0,r)) _)) 0 0 = _ at hBlock
  rw [Energy.spatialBlock_assemble,Energy.spatialBlock_assemble] at hBlock
  have hPow : (A.ψ (0,r))^4 = (ψ r)^4 := by simpa [H] using hBlock
  have hψEq := (pow_left_strictMonoOn₀ (n := 4) (by decide)).injOn hψA.le hψ.le hPow
  simp only [PilotRadialADM.lightSpeed,hL,hψEq,hS₀,add_zero]

/-- The value and the radial expansion on the actual family of selected
diamonds, expressed in the exact coordinates consumed by the grazing jet. -/
theorem rimDiamond_seed_speed_expansion {κ : Constants} {x : Realized κ}
    {e : QG.Canonical.Background x} {χ : Test} (hχ : Completion χ)
    {R b c : ℝ} (hb : b ∈ Ioo (0 : ℝ) R) (hSupp : ∀ s > R, completionProfile χ s = 0)
    (z : Param → Label) (D : ∀ p, QG.Canonical.Null.Diamond e b (z p))
    (A : ∀ p, PilotRadialADM (D p))
    (hSeed : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param), Seed κ χ p (z p)) :
    let S := fun (p q : Param) => (A p).lightSpeed q + (A p).shift q
    ∃ E T : Param → ℝ, ContDiffAt ℝ 1 E (0,c) ∧ ContDiffAt ℝ 1 T (0,c) ∧
      ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] (0,c),
        S p (0,b) = 1 + (-10) * p.1 * radialNewton χ p.2 b + p.1^2 * E p ∧
        HasDerivAt (fun r => S p (0,r))
          ((-10) * p.1 * deriv (radialNewton χ p.2) b + p.1^2 * T p) b := by
  intro S
  let a (p : Param) := e.lift (energyData κ (z p))
  let ψ (p : Param) := rimSeedConformalAt (a p)
  have hActual : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      Seed κ χ p (z p) ∧ Energy.Stationary κ (energyData κ (z p)) 0 (a p) ∧
        (∀ x : Space3, (a p).1.1 x = ψ p ‖x‖ ^ 4 - 1) ∧
        (∀ x : Space3, 0 ≤ ψ p ‖x‖) ∧ spatialMomentum κ (energyData κ (z p)) (a p) = 0 := by
    filter_upwards [hSeed] with p hp
    obtain ⟨hy,hStat,_⟩ := rimDiamond_stationary_at_zero (D p)
    obtain ⟨hConf,hNonneg,hMomentum,_⟩ :=
      rimSeed_stationary_radial e.stationaryBranch hχ hp hy hStat
    exact ⟨hp,hStat,hConf,hNonneg,hMomentum⟩
  obtain ⟨E,T,hE,hT,hExp⟩ := rimStationarySpeed_seed_expansion hχ hb hSupp z a ψ hActual
  refine ⟨E,T,hE,hT,?_⟩
  filter_upwards [hExp,hSeed,self_mem_nhdsWithin] with p hp hSeedP hPos
  have hEq := rimDiamond_seed_speed_at_zero (D p) (A p) hχ hSeedP (le_of_lt hPos) hb.1
  exact ⟨hEq.self_of_nhds.trans hp.1,hp.2.congr_of_eventuallyEq hEq⟩

private def rimSensitivityError (E : Param → ℝ) (p : Param) : Param :=
  (2 * E p + p.1 * fderiv ℝ E p (1,0), fderiv ℝ E p (0,1))

private theorem rimSensitivityError_continuousAt {E : Param → ℝ} {p : Param}
    (hE : ContDiffAt ℝ 1 E p) : ContinuousAt (rimSensitivityError E) p := by
  have hc := (hE.fderiv_right (m := 0) (by norm_num)).continuousAt
  have he := hE.continuousAt
  unfold rimSensitivityError
  fun_prop

/-- The two stationary rows of `selectedBondiRimJet`, with a common
remainder bound on a positive-strength neighbourhood. The open joint
C² speed germ permits commuting the candidate and radius derivatives. -/
theorem rimDiamond_seed_valueRadialSensitivity {κ : Constants} {x : Realized κ}
    {e : QG.Canonical.Background x} {χ : Test} (hχ : Completion χ)
    {R Rcore b c : ℝ} (hb : b ∈ Ioo (0 : ℝ) R) (hbcore : b ∈ Ioo (0 : ℝ) Rcore)
    (hSupp : ∀ s > R, completionProfile χ s = 0)
    (hCore : ∀ r ∈ Ioo (-Rcore) Rcore, completionProfile χ r = 1)
    (z : Param → Label) (D : ∀ p, QG.Canonical.Null.Diamond e b (z p))
    (A : ∀ p, PilotRadialADM (D p))
    (hSeed : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param), Seed κ χ p (z p))
    {O : Set (Param × Param)} (hO : IsOpen O)
    (hSmooth : ContDiffOn ℝ 2
      (fun q : Param × Param => (A q.1).lightSpeed q.2 + (A q.1).shift q.2) O)
    (hMem : ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param), (p,(0,b)) ∈ O) :
    let S := fun (p q : Param) => (A p).lightSpeed q + (A p).shift q
    ∃ C ≥ (0 : ℝ), ∀ᶠ p in 𝓝[{p : Param | 0 < p.1}] ((0,c) : Param),
      let q := (p,(0,b))
      let U := rimNewtonValue (newtonCentre χ p.2) (newtonCentreShape χ p.2) p.2 b
      let W := rimNewtonRadial p.2 b
      DifferentiableAt ℝ (fixedSensitivity S) q ∧ |S p q.2 - 1| ≤ C*p.1 ∧
      ∃ e₀ er : Param, ‖e₀‖ ≤ C ∧ ‖er‖ ≤ C ∧
        fixedSensitivity S q = weightShape p.1 ((-10 : ℝ) • U + p.1 • e₀) ∧
        fixedSensitivityRadius S q = weightShape p.1 ((-10 : ℝ) • W + p.1 • er) := by
  intro S
  obtain ⟨E,T,hE,hT,hExp⟩ := rimDiamond_seed_speed_expansion hχ hb hSupp z D A hSeed
  let J (p : Param) := (-10 : ℝ) * radialNewton χ p.2 b + p.1 * E p
  let B (p : Param) := |J p| + ‖rimSensitivityError E p‖ + ‖rimSensitivityError T p‖
  let C := B (0,c) + 1
  have hJ : ContinuousAt J (0,c) := by
    have ha := ((radialNewton_core_jet hχ hbcore hCore c).2.1.continuousAt).comp
      (show ContinuousAt (fun p : Param => p.2) (0,c) from continuous_snd.continuousAt)
    have he := hE.continuousAt
    unfold J
    fun_prop
  have he := rimSensitivityError_continuousAt hE
  have ht := rimSensitivityError_continuousAt hT
  have hB : ContinuousAt B (0,c) := by unfold B; fun_prop
  have hC : 0 ≤ C := by unfold C B; positivity
  have hBound : ∀ᶠ p in 𝓝 ((0,c) : Param), B p < C :=
    hB.tendsto.eventually_lt_const (by unfold C; linarith)
  have hLoc := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp hExp)
  have hLocO := eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp hMem)
  have hId : Tendsto (fun p : Param => p)
      (𝓝[{p : Param | 0 < p.1}] (0,c)) (𝓝 (0,c)) := nhdsWithin_le_nhds
  refine ⟨C,hC,?_⟩
  filter_upwards [hMem,self_mem_nhdsWithin,hId.eventually hLoc,hId.eventually hLocO,
    hId.eventually hBound,hId.eventually (hE.eventually (by simp)),hId.eventually (hT.eventually (by simp))]
    with p hq hPos hLocP hLocOP hBoundP hEp hTp
  let q : Param × Param := (p,(0,b))
  let U := rimNewtonValue (newtonCentre χ p.2) (newtonCentreShape χ p.2) p.2 b
  let W := rimNewtonRadial p.2 b
  have hPosP : 0 < p.1 := hPos
  have hNear : ∀ᶠ θ : Param in 𝓝 p, 0 < θ.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hPosP)
  obtain ⟨hU,hUc,hW,hWc⟩ := radialNewton_core_jet hχ hbcore hCore p.2
  have hValue : ∀ᶠ θ in 𝓝 p,
      S θ (0,b) = 1 + (-10) * θ.1 * radialNewton χ θ.2 b + θ.1^2 * E θ :=
    (hLocP.and hNear).mono fun _ h => (h.1 h.2).1
  have hRadial : ∀ᶠ θ in 𝓝 p, fderiv ℝ (S θ) (0,b) (0,1) =
      0 + (-10) * θ.1 * deriv (radialNewton χ θ.2) b + θ.1^2 * T θ := by
    filter_upwards [hLocP,hLocOP,hNear] with θ hExpθ hOθ hPosθ
    have hd := (hSmooth.contDiffAt (hO.mem_nhds (hOθ hPosθ))).differentiableAt (by norm_num)
    have hFixed := hd.hasFDerivAt.comp (0,b)
      ((hasFDerivAt_const (x := ((0,b) : Param)) (c := θ)).prodMk (hasFDerivAt_id (0,b)))
    have hRad := hFixed.differentiableAt.hasFDerivAt.comp_hasDerivAt b
      ((hasDerivAt_const b (0 : ℝ)).prodMk (hasDerivAt_id' b))
    exact (hRad.unique (hExpθ hPosθ).2).trans (by rw [zero_add])
  have hDiff := ((fixedSensitivity_contDiffOn (S := S) hO hSmooth).contDiffAt
    (hO.mem_nhds hq)).differentiableAt_one
  have hSpeedBound : |S p (0,b) - 1| ≤ C*p.1 := by
    have hFactor :
        1 + (-10) * p.1 * radialNewton χ p.2 b + p.1^2 * E p - 1 = p.1 * J p := by
      unfold J
      ring
    rw [hValue.self_of_nhds,hFactor,abs_mul,abs_of_pos hPosP,mul_comm C]
    have hJle : |J p| ≤ B p := by
      unfold B
      linarith [norm_nonneg (rimSensitivityError E p),norm_nonneg (rimSensitivityError T p)]
    exact mul_le_mul_of_nonneg_left (hJle.trans hBoundP.le) hPosP.le
  have hEbound : ‖rimSensitivityError E p‖ ≤ C := by
    have h : ‖rimSensitivityError E p‖ ≤ B p := by
      unfold B
      linarith [abs_nonneg (J p),norm_nonneg (rimSensitivityError T p)]
    exact h.trans hBoundP.le
  have hTbound : ‖rimSensitivityError T p‖ ≤ C := by
    have h : ‖rimSensitivityError T p‖ ≤ B p := by
      unfold B
      linarith [abs_nonneg (J p),norm_nonneg (rimSensitivityError E p)]
    exact h.trans hBoundP.le
  refine ⟨hDiff,hSpeedBound,rimSensitivityError E p,rimSensitivityError T p,hEbound,hTbound,?_,?_⟩
  · change fixedSensitivity (fun θ _ => S θ (0,b)) q = _
    simpa only [hU,rimSensitivityError,U] using
      (fixedSensitivity_of_strengthExpansion (p := (0,b)) hValue hUc
        (hEp.differentiableAt one_ne_zero))
  · rw [fixedSensitivityRadius,← fixedSensitivity_mixed (S := S) hO hSmooth hq (0,1)]
    change fixedSensitivity (fun θ _ => fderiv ℝ (S θ) (0,b) (0,1)) q = _
    simpa only [hW.deriv,rimSensitivityError,W] using
      (fixedSensitivity_of_strengthExpansion (p := (0,b)) hRadial hWc
        (hTp.differentiableAt one_ne_zero))

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
