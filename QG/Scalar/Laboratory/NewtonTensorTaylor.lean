import QG.Scalar.Laboratory.NewtonTensorFlow
import QG.Scalar.Laboratory.NewtonTensorChart
import QG.Scalar.Laboratory.NewtonMomentumReversal
import Mathlib.Analysis.Calculus.Taylor

/-! Taylor estimates for the actual signed tensor Newton flow reading. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open ScalarModel

variable {c : Constants} {x : Realized c}

private theorem tensor_time_taylor {f : ℝ → ℝ} {t K : ℝ} (ht : 0 < t)
    (hs : ∀ s ∈ Icc 0 t, ContDiffAt ℝ 3 f s)
    (hodd : (fun s => f (-s)) =ᶠ[𝓝 0] (fun s => -f s))
    (hK : ∀ s ∈ Icc 0 t, |iteratedDeriv 3 f s| ≤ K) :
    |f t - t * deriv f 0| ≤ K * t^3 / 2 := by
  have hzero : f 0 = 0 := by
    have hz := hodd.self_of_nhds
    simp only [neg_zero] at hz
    linarith
  have htwo : iteratedDeriv 2 f 0 = 0 := by
    have h := hodd.iteratedDeriv_eq 2
    rw [iteratedDeriv_comp_neg, iteratedDeriv_fun_neg] at h
    simp only [neg_zero, neg_sq, one_pow, one_smul] at h
    linarith
  have hmem : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl, ht.le⟩
  have hu := uniqueDiffOn_Icc ht
  have hchange (n : ℕ) (hn : n ≤ 3) {s : ℝ} (hm : s ∈ Icc 0 t) :
      iteratedDerivWithin n f (Icc 0 t) s = iteratedDeriv n f s := by
    exact iteratedDerivWithin_eq_iteratedDeriv hu ((hs s hm).of_le (by exact_mod_cast hn)) hm
  have hTaylor : taylorWithinEval f 2 (Icc 0 t) 0 t = t * deriv f 0 := by
    rw [taylor_within_apply]
    norm_num [Finset.sum_range_succ, hchange 0 (by decide) hmem, hchange 1 (by decide) hmem,
      hchange 2 (by decide) hmem, hzero, htwo, iteratedDeriv_one]
  have he := taylor_mean_remainder_bound (n := 2) ht.le
    (fun s hs' => (hs s hs').contDiffWithinAt) (show t ∈ Icc 0 t from ⟨ht.le, le_rfl⟩)
    (fun s hm => by simpa only [hchange 3 le_rfl hm, Real.norm_eq_abs] using hK s hm)
  rw [hTaylor] at he
  norm_num [Real.norm_eq_abs] at he
  exact he

private theorem tensor_iteratedDeriv_affine {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} (z : ℝ × ℝ) (g : ℝ →L[ℝ] ℝ × ℝ) (t : ℝ) (n : ℕ)
    (hf : ContDiffAt ℝ n f (z + g t)) :
    iteratedDeriv n (fun u => f (z + g u)) t =
      iteratedFDeriv ℝ n f (z + g t) (fun _ => g 1) := by
  let D (y : ℝ × ℝ) := f (z + y)
  have hD : ContDiffAt ℝ n D (g t) :=
    hf.comp (g t) (contDiffAt_const.add contDiffAt_id)
  obtain ⟨S, hS, hDS⟩ := hD.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUS, hU, ht⟩ := mem_nhds_iff.mp hS
  have hV : IsOpen (g ⁻¹' U) := hU.preimage g.continuous
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ n (D ∘ g) t _ = _
  rw [← iteratedFDerivWithin_of_isOpen n hV (show t ∈ g ⁻¹' U from ht),
    g.iteratedFDerivWithin_comp_right (hDS.mono hUS) hU.uniqueDiffOn hV.uniqueDiffOn ht le_rfl,
    iteratedFDerivWithin_of_isOpen n hU ht]
  change iteratedFDeriv ℝ n (fun y => f (z + y)) (g t) _ = _
  rw [iteratedFDeriv_comp_add_left]
  rfl

private def timeAxis : ℝ →L[ℝ] ℝ × ℝ :=
  (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)

private def amplitudeAxis : ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)

private theorem restrict_time {F : ℝ × ℝ → ℝ} (a t : ℝ) (n : ℕ)
    (hF : ContDiffAt ℝ n F (a,t)) :
    iteratedDeriv n (fun s => F (a,s)) t = iteratedFDeriv ℝ n F (a,t) (fun _ => (0,1)) := by
  simpa [timeAxis] using tensor_iteratedDeriv_affine (f := F) (a,0) timeAxis t n
    (by simpa [timeAxis] using hF)

private theorem restrict_amplitude {F : ℝ × ℝ → ℝ} (a t : ℝ) (n : ℕ)
    (hF : ContDiffAt ℝ n F (a,t)) :
    iteratedDeriv n (fun u => F (u,t)) a = iteratedFDeriv ℝ n F (a,t) (fun _ => (1,0)) := by
  simpa [amplitudeAxis] using tensor_iteratedDeriv_affine (f := F) (0,t) amplitudeAxis a n
    (by simpa [amplitudeAxis] using hF)

private theorem tensor_quadratic_taylor {g : ℝ → ℝ} {a K : ℝ} (ha : 0 < a)
    (hs : ∀ u ∈ Icc 0 a, ContDiffAt ℝ 2 g u) (hz : g 0 = 0) (hd : deriv g 0 = 0)
    (hb : ∀ u ∈ Icc 0 a, |iteratedDeriv 2 g u| ≤ K) : |g a| ≤ K * a^2 := by
  have hm : (0 : ℝ) ∈ Icc 0 a := ⟨le_rfl, ha.le⟩
  have hu := uniqueDiffOn_Icc ha
  have hchange (n : ℕ) (hn : n ≤ 2) {u : ℝ} (hm' : u ∈ Icc 0 a) :
      iteratedDerivWithin n g (Icc 0 a) u = iteratedDeriv n g u :=
    iteratedDerivWithin_eq_iteratedDeriv hu ((hs u hm').of_le (by exact_mod_cast hn)) hm'
  have hTaylor : taylorWithinEval g 1 (Icc 0 a) 0 a = 0 := by
    rw [taylor_within_apply]
    norm_num [Finset.sum_range_succ, hchange 0 (by decide) hm,
      hchange 1 (by decide) hm, hz, hd, iteratedDeriv_one]
  have h := taylor_mean_remainder_bound (n := 1) ha.le
    (fun _ hu' => (hs _ hu').contDiffWithinAt) (show a ∈ Icc 0 a from ⟨ha.le, le_rfl⟩)
    (fun _ hu' => by simpa only [hchange 2 le_rfl hu', Real.norm_eq_abs] using hb _ hu')
  rw [hTaylor] at h
  norm_num [Real.norm_eq_abs] at h
  exact h

private theorem tensor_third_time_of_even_vacuum (F : ℝ → ℝ → ℝ)
    (hSmooth : ContDiffAt ℝ 5 (fun y : ℝ × ℝ => F y.1 y.2) 0)
    (hVacuum : ∀ t, F 0 t = 0) {T : ℝ} (hT : 0 < T)
    (hEven : ∀ᶠ a : ℝ in 𝓝 0, ∀ t, |t| ≤ T → F (-a) t = F a t) :
    ∃ K > (0 : ℝ), ∃ r > (0 : ℝ), ∀ a t : ℝ, 0 < a → a < r → |t| < r →
      |iteratedDeriv 3 (F a) t| ≤ K * a^2 := by
  let S (y : ℝ × ℝ) := F y.1 y.2
  let G (y : ℝ × ℝ) := iteratedFDeriv ℝ 3 S y (fun _ => (0,1))
  let w : ℝ × ℝ := (1,0)
  have hS : ContDiffAt ℝ 5 S 0 := hSmooth
  have hG {y : ℝ × ℝ} (hy : ContDiffAt ℝ 5 S y) : ContDiffAt ℝ 2 G y := by
    let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 3 => ℝ × ℝ) ℝ (fun _ => (0,1))
    exact E.contDiff.contDiffAt.comp y (hy.iteratedFDeriv_right (by decide))
  have hB : ContinuousAt (fun y => |iteratedFDeriv ℝ 2 G y (fun _ => w)|) 0 := by
    let E := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ (fun _ => w)
    exact (E.continuous.continuousAt.comp ((hG hS).continuousAt_iteratedFDeriv
      (k := 2) (by decide))).abs
  let K := |iteratedFDeriv ℝ 2 G 0 (fun _ => w)| + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  have hD : ∀ᶠ y in 𝓝 (0 : ℝ × ℝ), |iteratedFDeriv ℝ 2 G y (fun _ => w)| < K :=
    hB.eventually_lt_const (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨R,hR,hLoc⟩ := Metric.eventually_nhds_iff.mp ((hS.eventually (by decide)).and hD)
  obtain ⟨A,hA,hEvenA⟩ := Metric.eventually_nhds_iff.mp hEven
  let r := min R (min A T)
  refine ⟨K, hK, r, lt_min hR (lt_min hA hT), fun a t ha har htr => ?_⟩
  have htR : |t| < R := htr.trans_le (min_le_left _ _)
  have htT : |t| < T := htr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hLoc' {u : ℝ} (hu : |u| < R) :
      ContDiffAt ℝ 5 S (u,t) ∧ |iteratedFDeriv ℝ 2 G (u,t) (fun _ => w)| < K :=
    hLoc (by simpa only [Prod.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero, sub_zero]
      using max_lt hu htR)
  let g (u : ℝ) := iteratedDeriv 3 (F u) t
  have hg (u : ℝ) (hu : |u| < R) : g u = G (u,t) := by
    change iteratedDeriv 3 (fun s => S (u,s)) t = iteratedFDeriv ℝ 3 S (u,t) (fun _ => (0,1))
    exact restrict_time u t 3 ((hLoc' hu).1.of_le (by decide))
  have hzero : g 0 = 0 := by
    change iteratedDeriv 3 (F 0) t = 0
    rw [show F 0 = 0 from funext hVacuum, iteratedDeriv_const_zero]
  have hEg : (fun u => g (-u)) =ᶠ[𝓝 0] g := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hA] with u hu
    have he : F (-u) =ᶠ[𝓝 t] F u := by
      filter_upwards [Ioo_mem_nhds (abs_lt.mp htT).1 (abs_lt.mp htT).2] with s hst
      exact hEvenA hu s (abs_lt.mpr hst).le
    exact he.iteratedDeriv_eq 3
  have hder : deriv g 0 = 0 := by
    have he := hEg.iteratedDeriv_eq 1
    rw [iteratedDeriv_comp_neg] at he
    simp only [neg_zero, pow_one, neg_one_smul, iteratedDeriv_one] at he
    linarith
  have hseg (u : ℝ) (hu : u ∈ Icc 0 a) : |u| < R := by
    rw [abs_of_nonneg hu.1]
    exact (hu.2.trans_lt har).trans_le (min_le_left _ _)
  have hDiff (u : ℝ) (hu : |u| < R) : ContDiffAt ℝ 2 (fun s => G (s,t)) u :=
    (hG (hLoc' hu).1).comp u (contDiffAt_id.prodMk contDiffAt_const)
  have hGerm (u : ℝ) (hu : |u| < R) : g =ᶠ[𝓝 u] (fun s => G (s,t)) := by
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const hu] with v hv
    exact hg v hv
  refine tensor_quadratic_taylor ha (fun u hu => ?_) hzero hder (fun u hu => ?_)
  · exact (hDiff u (hseg u hu)).congr_of_eventuallyEq (hGerm u (hseg u hu))
  · rw [(hGerm u (hseg u hu)).iteratedDeriv_eq 2,
      restrict_amplitude u t 2 (hG (hLoc' (hseg u hu)).1)]
    exact (hLoc' (hseg u hu)).2.le

/-- The third elapsed-time derivative is uniformly quadratic in strength
on a common signed slab of the exact TT trial. -/
theorem tensorNewtonSignal_third_time (B : QG.Canonical.Background x) (f : Test) (e : TT) :
    ∃ K > (0 : ℝ), ∃ r > (0 : ℝ), ∀ a t : ℝ, 0 < a → a < r → |t| < r →
      |iteratedDeriv 3 (tensorNewtonSignal B f e a) t| ≤ K * a^2 :=
  tensor_third_time_of_even_vacuum (tensorNewtonSignal B f e)
    ((newtonFlow_phase_joint_smooth B (configPulse f) ((-e,0),0)).of_le (by simp))
    (tensorNewtonSignal_zero_amplitude B f e)
    (div_pos B.positive.2.2.1 B.positive.2.1) (tensorNewtonSignal_even_amplitude B f e)

/-- The actual initial tensor phase has the signed quadratic coefficient
and a fourth-order error at positive small loading strengths. -/
theorem tensorNewtonSignal_initial_slope (B : QG.Canonical.Background x) (f : Test) (e : TT) :
    ∃ K > (0 : ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0,
      |deriv (tensorNewtonSignal B f e a) 0 - (c.kappa * forcePair f e / 2) * a^2| ≤ K * a^4 := by
  obtain ⟨K, hK, hC⟩ := tensorNewton_chartSlope x.Q.cutoff.chart f e
  have hRead := newtonFlow_hasDerivAt_zero_ray B (configPulse f) (((-e,0),0) : Label)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hC, hRead.filter_mono nhdsWithin_le_nhds] with a ha hd
  rw [show deriv (tensorNewtonSignal B f e a) 0 = _ from hd.deriv]
  exact ha

/-- The exact tensor part of the Newton force bound follows from momentum
reversal of the installed background. The signed force coefficient is positive. -/
theorem tensorNewtonSignal_newton_remainder_of_reversal (B : QG.Canonical.Background x)
    (hrev : NewtonFlowMomentumReversal B) (f : Test) (e : TT) (hpair : 0 < forcePair f e) :
    ∃ K > (0 : ℝ), ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      let T := y.1^2 * y.2 * forcePair f e / 2
      |tensorNewtonSignal B f e y.1 y.2 - T * c.kappa| ≤ T * (K * (y.1^2 + y.2^2)) := by
  let F := tensorNewtonSignal B f e
  let d := forcePair f e / 2
  have hd : 0 < d := div_pos hpair (by norm_num)
  let Q := c.kappa * forcePair f e / 2
  obtain ⟨Ki,hKi,hinit⟩ := tensorNewtonSignal_initial_slope B f e
  obtain ⟨Kt,hKt,r,hr,hthird⟩ := tensorNewtonSignal_third_time B f e
  let K := max Ki Kt
  have hK : 0 < K := hKi.trans_le (le_max_left _ _)
  have hsmooth : ContDiffAt ℝ 3 (fun y : ℝ × ℝ => F y.1 y.2) 0 :=
    (newtonFlow_phase_joint_smooth B (configPulse f) ((-e,0),0)).of_le (by simp)
  obtain ⟨R,hR,hLoc⟩ := Metric.eventually_nhds_iff.mp (hsmooth.eventually (by decide))
  let s := min r R
  have hs : 0 < s := lt_min hr hR
  have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have hnear : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ |a| < s :=
    hp.and (continuous_abs.continuousAt.continuousWithinAt.eventually_lt_const
      (show |(0 : ℝ)| < s by simpa only [abs_zero]))
  have hodd := tensorNewtonSignal_time_odd_of_reversal B hrev f e
  refine ⟨K / d, div_pos hK hd, ?_⟩
  filter_upwards [((hodd.and hinit).prod_mk hnear), hnear.prod_mk hnear] with y hy hy'
  have ha := hy'.1.1
  have ht := hy'.2.1
  have hLocal (u : ℝ) (hu : u ∈ Icc 0 y.2) : ContDiffAt ℝ 3 (F y.1) u := by
    have hdist : dist (y.1,u) (0 : ℝ × ℝ) < R := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, Prod.fst_zero, Prod.snd_zero,
        sub_zero, sub_zero, abs_of_nonneg hu.1]
      exact max_lt (hy'.1.2.trans_le (min_le_right _ _))
        (hu.2.trans_lt ((le_abs_self _).trans_lt (hy'.2.2.trans_le (min_le_right _ _))))
    have hL : ContDiffAt ℝ 3 (fun v : ℝ => (y.1,v)) u :=
      contDiffAt_const.prodMk contDiffAt_id
    exact (hLoc hdist).comp u hL
  have h3 (u : ℝ) (hu : u ∈ Icc 0 y.2) : |iteratedDeriv 3 (F y.1) u| ≤ K * y.1^2 := by
    have hu' : |u| < r := by
      rw [abs_of_nonneg hu.1]
      exact hu.2.trans_lt ((le_abs_self _).trans_lt (hy'.2.2.trans_le (min_le_left _ _)))
    exact (hthird _ _ ha ((le_abs_self _).trans_lt (hy'.1.2.trans_le (min_le_left _ _))) hu').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hrate := tensor_time_taylor ht hLocal hy.1.1 h3
  have hS : |deriv (F y.1) 0 - Q * y.1^2| ≤ K * y.1^4 :=
    hy.1.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ha.le _))
  have hE : F y.1 y.2 - y.1^2 * y.2 * forcePair f e / 2 * c.kappa =
      (F y.1 y.2 - y.2 * deriv (F y.1) 0) + y.2 * (deriv (F y.1) 0 - Q * y.1^2) := by
    dsimp only [Q]
    ring
  change |F y.1 y.2 - y.1^2 * y.2 * forcePair f e / 2 * c.kappa| ≤ _
  rw [hE]
  have hA : 0 ≤ K * y.1^2 * y.2^3 := by positivity
  calc
    _ ≤ K * y.1^2 * y.2^3 / 2 + K * y.1^4 * y.2 := by
      refine (abs_add_le _ _).trans (add_le_add hrate ?_)
      rw [abs_mul, abs_of_pos ht]
      simpa only [mul_comm y.2] using mul_le_mul_of_nonneg_left hS ht.le
    _ ≤ K * y.1^2 * y.2^3 + K * y.1^4 * y.2 := by linarith
    _ = _ := by
      have he : y.1^2 * y.2 * forcePair f e / 2 = d * (y.1^2 * y.2) := by
        dsimp only [d]
        ring
      rw [he]
      field_simp [hd.ne']
      ring

/-- One momentum-reversal law supplies both shape-normalized force remainders
on the very same background. Amplitude and wait are chosen before the large-size limit. -/
theorem newtonFlowForceBounds_of_reversal (B : QG.Canonical.Background x)
    (hrev : NewtonFlowMomentumReversal B) {p q f : Test} {e : TT} (hcal : calibrationData p q f e) :
    NewtonFlowForceBounds B p q f e := by
  have hlink := (calibration_links_pos hcal).2
  have hpair := hcal.2.2.2.2.2
  obtain ⟨Ks,hKs,hs⟩ := scalarNewtonSignal_newton_remainder_of_reversal B hrev hcal
  obtain ⟨Kt,hKt,ht⟩ := tensorNewtonSignal_newton_remainder_of_reversal B hrev f e hpair
  let K := max Ks Kt
  have hp : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  refine ⟨K, hKs.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hs, ht, hp.prod_mk hp] with y hS hT hy
  obtain ⟨ha, ht₀⟩ := hy
  have hA : 0 ≤ 14 * Real.pi * y.1^3 * y.2 * linkEnergy q p := by positivity
  have hT₀ : 0 ≤ y.1^2 * y.2 * forcePair f e / 2 := by positivity
  have hC : 0 ≤ y.1^2 + y.2^2 := by positivity
  exact ⟨hS.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hC) hA),
    hT.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) hC) hT₀)⟩

/-- Exact canonical evolution, its momentum reversal, and the original
relative energy law supply measured G and the signed tensor calibration. -/
theorem newton_calibration_of_reversal (w : Field x) (B : QG.Canonical.Background x)
    {S : History → Tangent} (H : QG.Canonical.Trajectories w B S) (E : RelativeEnergy w)
    (hrev : NewtonFlowMomentumReversal B) :
    MeasuredG w (measuredNewton c) ∧ QG.Canonical.signedTensor w :=
  newton_calibration_of_trajectories w B H E (fun _ _ _ _ => newtonFlowForceBounds_of_reversal B hrev)

/-- The canonical trajectories and the relative energy law supply the
three Newton calibrations and the signed tensor comparison on one field. -/
theorem newton_calibration (w : Field x) (B : QG.Canonical.Background x)
    {S : History → Tangent} (H : QG.Canonical.Trajectories w B S) (E : RelativeEnergy w) :
    MeasuredG w (measuredNewton c) ∧ QG.Canonical.signedTensor w :=
  newton_calibration_of_reversal w B H E (newtonFlowMomentumReversal B)

end QG.Scalar.Laboratory
