import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentSmoothness
import Mathlib.Analysis.Calculus.Taylor

/-! A left Taylor path on the normalized supported trial ball. -/

noncomputable section
open Filter Set
open scoped Asymptotics BoundedContinuousFunction ContDiff Interval NNReal Topology

namespace QG.Scalar.Scattering

open private mixedTrialBall from QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentPicard

private def realTaylorSum (f : ℝ → ℝ) (j : ℕ) (h y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range j, h ^ i / (i.factorial : ℝ) * iteratedDeriv i f y

def mixedAdjustmentTaylorLog {T : ℝ} (r : MixedAdjustmentTrial T) (j : ℕ) (h y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range j, h ^ i / (i.factorial : ℝ) *
    iteratedDeriv i (mixedAdjustmentLogProfile r) y

private theorem taylorWithinEval_eq_realTaylorSum {f : ℝ → ℝ} {n : ℕ} {s : Set ℝ} {x : ℝ}
    (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (hf : ContDiffAt ℝ n f x) (y : ℝ) :
    taylorWithinEval f n s x y = realTaylorSum f (n+1) (y-x) x := by
  rw [taylor_within_apply, realTaylorSum]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [iteratedDerivWithin_eq_iteratedDeriv hs (hf.of_le (by exact_mod_cast hin)) hx,
    smul_eq_mul, div_eq_mul_inv, mul_comm ((i.factorial : ℝ)⁻¹)]

private theorem norm_mixedAdjustmentTaylorLog_sub_le {T : ℝ} (r : MixedAdjustmentTrial T)
    (hr : ContDiff ℝ ∞ (mixedAdjustmentLogProfile r)) {j : ℕ} (hj : 0 < j)
    {B : ℝ} (hB : ∀ y, ‖iteratedDeriv j (mixedAdjustmentLogProfile r) y‖ ≤ B)
    {h : ℝ} (hh : h < 0) (y : ℝ) :
    ‖mixedAdjustmentTaylorLog r j h y - mixedAdjustmentLogProfile r (y+h)‖ ≤
      B * ‖h‖ ^ j / (j.factorial : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let f := mixedAdjustmentLogProfile r
  have hne : y ≠ y+h := by linarith
  have hs := (contDiff_infty.mp hr (n+1)).contDiffOn (s := uIcc y (y+h))
  obtain ⟨z, _, hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hs
  rw [taylorWithinEval_eq_realTaylorSum (uniqueDiffOn_uIcc hne) (left_mem_uIcc)
    ((contDiff_infty.mp hr n).contDiffAt), add_sub_cancel_left] at hz
  change ‖realTaylorSum f (n+1) h y - f (y+h)‖ ≤ _
  rw [norm_sub_rev, hz, norm_div, norm_mul, norm_pow,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hB z) (pow_nonneg (norm_nonneg _) _))
    (Nat.cast_nonneg _)

/-- The Taylor polynomial shifted back from a later base point stays on the
supported trial ball and has the uniform Lagrange remainder as its distance. -/
theorem eventually_exists_mixedAdjustmentTaylorPath {T : ℝ} (r : MixedAdjustmentTrial T)
    (hr : ‖r.val‖ < 1) (hSmooth : ContDiff ℝ ∞ (mixedAdjustmentLogProfile r))
    {j : ℕ} (hj : 0 < j) {B : ℝ} (hB : 0 ≤ B)
    (hDerivative : ∀ y, ‖iteratedDeriv j (mixedAdjustmentLogProfile r) y‖ ≤ B) :
    ∀ᶠ h in 𝓝[<] (0 : ℝ), ∃ r' : MixedAdjustmentTrial T,
      (∀ y, mixedAdjustmentLogProfile r' (y+h) = mixedAdjustmentTaylorLog r j h y) ∧
      dist r' r ≤ B * ‖h‖ ^ j / (j.factorial : ℝ) := by
  let error (h : ℝ) := B * ‖h‖ ^ j / (j.factorial : ℝ)
  have hError : Continuous error := by dsimp [error]; fun_prop
  have hSmall : ∀ᶠ h in 𝓝 (0 : ℝ), error h < 1 - ‖r.val‖ := by
    apply hError.continuousAt.eventually_lt continuousAt_const
    simpa [error, zero_pow hj.ne'] using sub_pos.mpr hr
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0),
    hSmall.filter_mono nhdsWithin_le_nhds] with h hh hsmall
  have hh' : h < 0 := hh
  let q (t : PositiveMassParameter) := mixedAdjustmentTaylorLog r j h (Real.log t.val - h)
  have hq : Continuous q := by
    dsimp only [q, mixedAdjustmentTaylorLog]
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (((contDiff_infty.mp hSmooth i).continuous_iteratedDeriv i le_rfl).comp
      ((Real.continuousOn_log.comp_continuous continuous_subtype_val
        (fun t => t.property.ne')).sub continuous_const))
  have hclose (t : PositiveMassParameter) : ‖q t - r.val t‖ ≤ error h := by
    have hlog : mixedAdjustmentLogProfile r (Real.log t.val - h + h) = r.val t := by
      simp only [sub_add_cancel, mixedAdjustmentLogProfile]
      congr 1
      exact Subtype.ext (Real.exp_log t.property)
    simpa only [hlog] using norm_mixedAdjustmentTaylorLog_sub_le r hSmooth hj hDerivative hh'
      (Real.log t.val - h)
  have hBound (t : PositiveMassParameter) : ‖q t‖ ≤ 1 := by
    calc
      ‖q t‖ ≤ ‖q t - r.val t‖ + ‖r.val t‖ := norm_le_norm_sub_add _ _
      _ ≤ error h + ‖r.val‖ := add_le_add (hclose t) (r.val.norm_coe_le_norm t)
      _ ≤ 1 := by linarith
  let R : PositiveMassParameter →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup q hq 1 hBound
  have hR : ⇑R = q := rfl
  have hSupport (t : PositiveMassParameter) (ht : T ≤ t.val) : R t = 0 := by
    let y := Real.log t.val - h
    have hy : T < Real.exp y := by
      have hexp : Real.exp (Real.log t.val) < Real.exp y := Real.exp_lt_exp.mpr (by dsimp [y]; linarith)
      rw [Real.exp_log t.property] at hexp
      exact ht.trans_lt hexp
    have hnear : ∀ᶠ z in 𝓝 y, T < Real.exp z :=
      continuousAt_const.eventually_lt Real.continuous_exp.continuousAt hy
    have hzero : mixedAdjustmentLogProfile r =ᶠ[𝓝 y] fun _ ↦ 0 :=
      hnear.mono fun z hz => r.property.2 _ hz.le
    change realTaylorSum (mixedAdjustmentLogProfile r) j h y = 0
    unfold realTaylorSum
    apply Finset.sum_eq_zero
    intro i _
    simp only [hzero.iteratedDeriv_eq i, iteratedDeriv_const, ite_self, mul_zero]
  let r' : MixedAdjustmentTrial T := ⟨R, (BoundedContinuousFunction.norm_le (by norm_num)).mpr hBound,
    hSupport⟩
  refine ⟨r', ?_, ?_⟩
  · intro y
    change q ⟨Real.exp (y+h), Real.exp_pos (y+h)⟩ = _
    simp only [q, Real.log_exp, add_sub_cancel_right]
  · change dist R r.val ≤ error h
    refine (BoundedContinuousFunction.dist_le (by dsimp [error]; positivity)).mpr fun t => ?_
    simpa only [dist_eq_norm, hR] using hclose t

private theorem realTaylorSum_isLittleO_at_zero {f : ℝ → ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ n f 0) :
    (fun h ↦ f h - realTaylorSum f (n+1) h 0) =o[𝓝 (0 : ℝ)] fun h ↦ h ^ n := by
  obtain ⟨u, hu, hOn⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.mp hu
  have h0 : (0 : ℝ) ∈ Metric.ball 0 ε := Metric.mem_ball_self hε
  have hTaylor := taylor_isLittleO (convex_ball (0 : ℝ) ε) h0 (hOn.mono hεu)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hε)] at hTaylor
  simpa only [taylorWithinEval_eq_realTaylorSum Metric.isOpen_ball.uniqueDiffOn h0 hf, sub_zero]
    using hTaylor

private theorem norm_iteratedDeriv_le_of_left_taylor_bound {f : ℝ → ℝ} {j : ℕ} {K : ℝ}
    (hf : ContDiffAt ℝ j f 0)
    (hbound : ∀ᶠ h in 𝓝[<] (0 : ℝ), ‖f h‖ ≤ K * ‖h‖ ^ j / (j.factorial : ℝ)) :
    ‖iteratedDeriv j f 0‖ ≤ K := by
  have hleft : ∀ᶠ h in 𝓝[<] (0 : ℝ), h < 0 := self_mem_nhdsWithin
  have hquotient (n : ℕ) (hn : n ≤ j) (hlower : ∀ i < n, iteratedDeriv i f 0 = 0) :
      Tendsto (fun h ↦ f h / h ^ n) (𝓝[<] (0 : ℝ))
        (𝓝 (iteratedDeriv n f 0 / (n.factorial : ℝ))) := by
    have hTaylor := (realTaylorSum_isLittleO_at_zero (hf.of_le (by exact_mod_cast hn))).mono
      (show 𝓝[<] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)
    have hrem := hTaylor.tendsto_div_nhds_zero
    have hsum (h : ℝ) : realTaylorSum f (n+1) h 0 =
        h ^ n / (n.factorial : ℝ) * iteratedDeriv n f 0 := by
      rw [realTaylorSum, Finset.sum_range_succ]
      rw [Finset.sum_eq_zero (fun i hi => by rw [hlower i (Finset.mem_range.mp hi), mul_zero]), zero_add]
    have hlimit := hrem.add (tendsto_const_nhds (x := iteratedDeriv n f 0 / (n.factorial : ℝ)))
    rw [zero_add] at hlimit
    refine hlimit.congr' (hleft.mono fun h hh => ?_)
    have hne : h ^ n ≠ 0 := pow_ne_zero _ hh.ne
    have hcoef : (h ^ n / (n.factorial : ℝ) * iteratedDeriv n f 0) / h ^ n =
        iteratedDeriv n f 0 / (n.factorial : ℝ) := by
      field_simp [hne]
    change (f h - realTaylorSum f (n+1) h 0) / h ^ n +
      iteratedDeriv n f 0 / (n.factorial : ℝ) = f h / h ^ n
    rw [hsum, sub_div, hcoef, sub_add_cancel]
  have hquotientBound (n : ℕ) (hn : n ≤ j) :
      ∀ᶠ h in 𝓝[<] (0 : ℝ), ‖f h / h ^ n‖ ≤
        (K / (j.factorial : ℝ)) * ‖h‖ ^ (j-n) := by
    filter_upwards [hbound, hleft] with h hb hh
    rw [norm_div, norm_pow]
    refine (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hh.ne) _)).mpr (hb.trans_eq ?_)
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
    ring
  have hlower : ∀ n < j, iteratedDeriv n f 0 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      have hlim := hquotient n hn.le (fun i hi => ih i hi (hi.trans hn))
      have hcont : ContinuousAt (fun h : ℝ ↦ (K / (j.factorial : ℝ)) * ‖h‖ ^ (j-n)) 0 := by
        fun_prop
      have hd : j-n ≠ 0 := by omega
      have hzero : Tendsto (fun h : ℝ ↦ (K / (j.factorial : ℝ)) * ‖h‖ ^ (j-n))
          (𝓝[<] (0 : ℝ)) (𝓝 0) := by
        simpa only [norm_zero, zero_pow hd, mul_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      have hnorm := le_of_tendsto_of_tendsto hlim.norm hzero (hquotientBound n hn.le)
      have heq := norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
      exact (div_eq_zero_iff.mp heq).resolve_right (by positivity)
  have hlim := (hquotient j le_rfl hlower).norm
  have hfinal := le_of_tendsto hlim (by
    simpa only [Nat.sub_self, pow_zero, mul_one] using (hquotientBound j le_rfl))
  have hfac : 0 < (j.factorial : ℝ) := by positivity
  rwa [norm_div, Real.norm_of_nonneg hfac.le, div_le_div_iff_of_pos_right hfac] at hfinal

/-- A left Taylor path and a measured scalar germ separate the highest
input derivative from the lower-order part of the update. -/
theorem norm_iteratedDeriv_mixedAdjustment_of_taylor {T : ℝ}
    {Φ : MixedAdjustmentTrial T → MixedAdjustmentTrial T}
    (hΦ : ContractingWith (1/2 : ℝ≥0) Φ)
    (r : MixedAdjustmentTrial T) (hr : ‖r.val‖ < 1)
    (hSmooth : ContDiff ℝ ∞ (mixedAdjustmentLogProfile r)) {j : ℕ} (hj : 0 < j)
    {B : ℝ} (hB : 0 ≤ B)
    (hDerivative : ∀ y, ‖iteratedDeriv j (mixedAdjustmentLogProfile r) y‖ ≤ B)
    (x : ℝ) (g : ℝ → ℝ) (hΦSmooth : ContDiffAt ℝ j (mixedAdjustmentLogProfile (Φ r)) x)
    (hgSmooth : ContDiffAt ℝ j g 0)
    (hgPath : ∀ᶠ h in 𝓝[<] (0 : ℝ), ∀ r' : MixedAdjustmentTrial T,
      (∀ y, mixedAdjustmentLogProfile r' (y+h) = mixedAdjustmentTaylorLog r j h y) →
        mixedAdjustmentLogProfile (Φ r') (x+h) = g h)
    {C : ℝ} (hC : ‖iteratedDeriv j g 0‖ ≤ C) :
    ‖iteratedDeriv j (mixedAdjustmentLogProfile (Φ r)) x‖ ≤ B / 2 + C := by
  let F (h : ℝ) := mixedAdjustmentLogProfile (Φ r) (x+h)
  have hF : ContDiffAt ℝ j F 0 := by
    have hShift : ContDiffAt ℝ j (fun h : ℝ ↦ x+h) 0 := by fun_prop
    exact (show ContDiffAt ℝ j (mixedAdjustmentLogProfile (Φ r)) (x+0) by
      simpa only [add_zero] using hΦSmooth).comp 0 hShift
  have hbound : ∀ᶠ h in 𝓝[<] (0 : ℝ), ‖(F - g) h‖ ≤
      (B / 2) * ‖h‖ ^ j / (j.factorial : ℝ) := by
    filter_upwards [eventually_exists_mixedAdjustmentTaylorPath r hr hSmooth hj hB hDerivative,
      hgPath] with h hpath hagree
    obtain ⟨r', hr', hdist⟩ := hpath
    change ‖mixedAdjustmentLogProfile (Φ r) (x+h) - g h‖ ≤ _
    rw [← hagree r' hr', ← dist_eq_norm]
    have hhalf : dist (Φ r) (Φ r') ≤ (1/2 : ℝ) * dist r' r := by
      rw [dist_comm r' r]
      exact_mod_cast hΦ.toLipschitzWith.dist_le_mul r r'
    calc
      _ ≤ dist (Φ r) (Φ r') :=
        BoundedContinuousFunction.dist_coe_le_dist ⟨Real.exp (x+h), Real.exp_pos (x+h)⟩
      _ ≤ (1/2 : ℝ) * dist r' r := hhalf
      _ ≤ (1/2 : ℝ) * (B * ‖h‖ ^ j / (j.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hdist (by norm_num)
      _ = (B / 2) * ‖h‖ ^ j / (j.factorial : ℝ) := by ring
  have hdiff := norm_iteratedDeriv_le_of_left_taylor_bound (hF.sub hgSmooth) hbound
  rw [iteratedDeriv_fun_sub hF hgSmooth] at hdiff
  have hTranslate : iteratedDeriv j F 0 = iteratedDeriv j (mixedAdjustmentLogProfile (Φ r)) x := by
    simp only [F, iteratedDeriv_comp_const_add, add_zero]
  rw [hTranslate] at hdiff
  exact (norm_le_norm_sub_add _ (iteratedDeriv j g 0)).trans (add_le_add hdiff hC)

end QG.Scalar.Scattering
