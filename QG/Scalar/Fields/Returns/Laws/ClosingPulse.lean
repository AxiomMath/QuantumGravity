import QG.Boson.Annulus.InverseSlice
import QG.Boson.FreeFlight
import QG.Scalar.Fields.Returns.Laws.RareSymbol
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! The two-kick closing list and its rare-radiation open legs. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ContDiff InnerProductSpace SchwartzMap Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Boson.Annulus

private theorem annularProduct_contDiff {f : Space3 → ℂ} {r R : ℝ}
    (hs : ContDiff ℝ ∞ f) (hr : 0 < r)
    (hzero : ∀ k, ‖k‖ ∉ Set.Icc r R → f k = 0) {g : Space3 → ℂ}
    (hg : ∀ k ≠ 0, ContDiffAt ℝ ∞ g k) : ContDiff ℝ ∞ (fun k => g k * f k) := by
  apply contDiff_iff_contDiffAt.mpr
  intro k
  by_cases hk : k = 0
  · subst k
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(0 : Space3)‖ < r by simpa only [norm_zero])] with k hk
    simp only [hzero k (fun h => (not_le_of_gt hk) h.1), mul_zero]
  · exact (hg k hk).mul hs.contDiffAt

private theorem annularProfile_compact {f : Space3 → ℂ} {R : ℝ}
    (hzero : ∀ k, R < ‖k‖ → f k = 0) : HasCompactSupport f := by
  apply (isCompact_closedBall (0 : Space3) R).of_isClosed_subset isClosed_closure
  apply closure_minimal _ Metric.isClosed_closedBall
  intro k hk
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h => hk (hzero k h)

/-- Fourier synthesis of a real Schwartz label from an annular screened amplitude. -/
theorem annularAmplitude_exists_label {h : ℝ} (hh : 0 < h) {f : Amp}
    (hf : Annular f) (hscreen : ∀ k, Screen k (f k)) :
    ∃ z : Label, amplitude h z = f := by
  obtain ⟨r, R, hr, _, hzero⟩ := hf.2.2
  let w (k : Space3) := Real.sqrt (2 * h * ‖k‖)
  let d (k : Space3) := w k / ‖k‖
  have hw (k : Space3) (hk : k ≠ 0) : ContDiffAt ℝ ∞ w k :=
    (contDiffAt_const.mul (contDiffAt_norm ℝ hk)).sqrt
      (mul_ne_zero (by positivity) (norm_ne_zero_iff.mpr hk))
  have hd (k : Space3) (hk : k ≠ 0) : ContDiffAt ℝ ∞ d k :=
    (hw k hk).div (contDiffAt_norm ℝ hk) (norm_ne_zero_iff.mpr hk)
  have hcompact (a : Component) : HasCompactSupport (fun k => f k a) :=
    annularProfile_compact fun k hk =>
      congrFun (hzero k (fun ha => (not_le_of_gt hk) ha.2)) a
  have hsmooth (a : Component) {g : Space3 → ℝ}
      (hg : ∀ k ≠ 0, ContDiffAt ℝ ∞ g k) :
      ContDiff ℝ ∞ (fun k => (g k : ℂ) * f k a) :=
    annularProduct_contDiff (contDiff_infty.mpr (hf.2.1 a)) hr
      (fun k hk => congrFun (hzero k hk) a)
      (fun k hk => Complex.ofRealCLM.contDiff.contDiffAt.comp k (hg k hk))
  let u (a : Component) : 𝓢(Space3, ℂ) :=
    ((hcompact a).mul_left (f := fun k => (d k : ℂ))).toSchwartzMap (hsmooth a hd)
  let v (a : Component) : 𝓢(Space3, ℂ) :=
    ((hcompact a).mul_left (f := fun k => (w k : ℂ))).toSchwartzMap (hsmooth a hw)
  have hus (k : Space3) : Screen k (fun a => u a k) := screen_smul (d k : ℂ) (hscreen k)
  have hvs (k : Space3) : Screen k (fun a => v a k) := screen_smul (w k : ℂ) (hscreen k)
  have huv (a : Component) (k : Space3) : (‖k‖ : ℂ) * u a k = v a k := by
    change (‖k‖ : ℂ) * ((d k : ℂ) * f k a) = (w k : ℂ) * f k a
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    dsimp only [d]
    by_cases hk : k = 0
    · simp [hk, w]
    · field_simp [norm_ne_zero_iff.mpr hk]
  have hfixed (a : Component) (k : Space3) :
      (‖k‖ : ℂ) * fixedPart (u a) k = fixedPart (v a) k := by
    change (‖k‖ : ℂ) * ((1 / 2 : ℂ) * (u a k + conj (u a (-k)))) =
      (1 / 2 : ℂ) * (v a k + conj (v a (-k)))
    have he : (‖k‖ : ℂ) * conj (u a (-k)) = conj (v a (-k)) := by
      simpa only [map_mul, Complex.conj_ofReal, norm_neg] using congrArg conj (huv a (-k))
    rw [mul_left_comm, mul_add, huv, he]
  obtain ⟨q, hq⟩ := fourierSlice_preimage (fun a => fixedPart (u a)) (fixedPart_screen hus)
    (fun a k => fixedPart_reflect (u a) k)
  obtain ⟨p, hp⟩ := fourierSlice_preimage (fun a => otherFixedPart (v a)) (otherFixedPart_screen hvs)
    (fun a k => otherFixedPart_reflect (v a) k)
  refine ⟨(q, p), ?_⟩
  funext k a
  change ((‖k‖ : ℂ) * fourierSlice q k a + Complex.I * fourierSlice p k a) / (w k : ℂ) = f k a
  rw [hq, hp, hfixed, fixedParts_sum]
  change (w k : ℂ) * f k a / (w k : ℂ) = f k a
  by_cases hk : k = 0
  · subst k
    have h := hzero 0 (fun ha => hr.not_ge (by simpa only [norm_zero] using ha.1))
    simp [h]
  · have hwpos : 0 < w k := Real.sqrt_pos.mpr
      (mul_pos (by positivity) (norm_pos_iff.mpr hk))
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hwpos.ne')

private theorem amplitude_screen (c : Constants) (z : Label) (k : Space3) :
    Screen k (amplitude c.hbar z k) := by
  rw [Labels.amplitude_eq_weighted c.quantum, Pi.smul_apply, Pi.add_apply, Pi.smul_apply]
  exact screen_smul _ (screen_add (screen_smul _ (fourierSlice_screen z.1 k))
    (screen_smul _ (screen_smul _ (fourierSlice_screen z.2 k))))

private theorem cancelFlight_annular (T : ℝ) {f : Amp} (hf : Annular f) :
    Annular (-freeFlight T f) := by
  obtain ⟨r, R, hr, hR, hzero⟩ := hf.2.2
  refine ⟨?_, ?_, ⟨r, R, hr, hR, ?_⟩⟩
  · simpa only [neg_one_smul] using amplitude_smul (-1 : ℂ) (freeFlight_valid T hf.1)
  · intro a m
    apply (contDiff_infty.mp ?_) m
    simp only [Pi.neg_apply, freeFlight, ← neg_mul]
    apply annularProduct_contDiff (contDiff_infty.mpr (hf.2.1 a)) hr
      (fun k hk => congrFun (hzero k hk) a)
    intro k hk
    exact ((contDiffAt_const.mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp k (contDiffAt_const.mul
        (contDiffAt_norm ℝ hk)))).cexp).neg
  · intro k hk
    funext a
    simp [freeFlight, hzero k hk]

private theorem cancelPulse_exists (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) :
    ∃ w : Label, amplitude c.hbar w = -freeFlight T (amplitude c.hbar z) :=
  annularAmplitude_exists_label c.quantum (cancelFlight_annular T hz) fun k => by
    have he : (-freeFlight T (amplitude c.hbar z)) k =
        (-Complex.exp (-Complex.I * (T * ‖k‖ : ℝ))) • amplitude c.hbar z k := by
      funext a
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, freeFlight, neg_mul]
    rw [he]
    exact screen_smul _ (amplitude_screen c z k)

/-- The second physical label is the inverse Fourier synthesis of minus the first
label's free rotation through the full wait. -/
def cancelPulse (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) : Label :=
  (cancelPulse_exists c T z hz).choose

theorem cancelPulse_amplitude (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) :
    amplitude c.hbar (cancelPulse c T z hz) = -freeFlight T (amplitude c.hbar z) :=
  (cancelPulse_exists c T z hz).choose_spec

/-- Kick, wait for `T`, and add the compensating kick at the end of the list. -/
def closingPulse (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) : History :=
  [(z, T), (cancelPulse c T z hz, 0)]

theorem closingPulse_dated (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) :
    dated (closingPulse c T z hz) = [(z, T), (cancelPulse c T z hz, 0)] := by
  simp [closingPulse, dated, duration]

theorem closingPulse_duration (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) : duration (closingPulse c T z hz) = T := by
  simp [closingPulse, duration]

theorem closingPulse_forward (c : Constants) {T : ℝ} (hT : 0 ≤ T) (z : Label)
    (hz : Annular (amplitude c.hbar z)) : Forward (closingPulse c T z hz) := by
  intro e he
  simp only [closingPulse, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact hT
  · exact le_rfl

private theorem zeroFlight (f : Amp) : freeFlight 0 f = f := by
  funext k a
  simp [freeFlight]

theorem closingPulse_closing (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) : closing c (closingPulse c T z hz) := by
  constructor
  · intro e he
    simp only [closingPulse, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact hz
    · rw [cancelPulse_amplitude]
      exact cancelFlight_annular T hz
  · rw [closingPulse_dated]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      zeroFlight, cancelPulse_amplitude, add_neg_cancel]
    exact EventuallyEq.rfl

theorem closingPulse_scalarList (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (hs : ScalarOnly (amplitude c.hbar z)) :
    scalarList c (closingPulse c T z hz) := by
  intro e he
  simp only [closingPulse, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact hs
  · rw [cancelPulse_amplitude]
    filter_upwards [hs] with k hk i j
    simp [freeFlight, hk i j]

theorem closingPulse_openLeg_positive (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (l : Space3) (A : ℝ) :
    openLeg c (closingPulse c T z hz) l A false =
      (cis (-T * A) - cis (-T * ‖l‖)) * amplitude c.hbar z l sc := by
  simp only [openLeg, closingPulse_dated, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, Bool.false_eq_true, ite_false, neg_zero, zero_mul, cancelPulse_amplitude,
    Pi.neg_apply, freeFlight, cis, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_mul, Complex.ofReal_mul, Complex.ofReal_neg, neg_mul, mul_neg]
  rw [sub_mul, sub_eq_add_neg]

theorem closingPulse_openLeg_negative (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) (l : Space3) (A : ℝ) :
    openLeg c (closingPulse c T z hz) l A true =
      (cis (-T * A) - cis (T * ‖l‖)) * conj (amplitude c.hbar z (-l) sc) := by
  simp only [openLeg, closingPulse_dated, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, ite_true, neg_zero, zero_mul, cancelPulse_amplitude, Pi.neg_apply, freeFlight, cis,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Complex.ofReal_mul, Complex.ofReal_neg,
    map_neg, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, norm_neg, neg_neg]
  rw [sub_mul, sub_eq_add_neg]

private theorem phase_ne_of_short_gap {T A w : ℝ} (hgap : 0 < T * (A - w))
    (hshort : T * (A - w) < 2 * Real.pi) : cis (-T * A) ≠ cis (-T * w) := by
  intro he
  have hexp := Complex.exp_eq_exp_iff_exp_sub_eq_one.mp he
  have harg : Complex.I * ((-T * A : ℝ) : ℂ) - Complex.I * ((-T * w : ℝ) : ℂ) =
      ((-(T * (A - w)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg] at hexp
  have hcos : Real.cos (-(T * (A - w))) = 1 := by
    simpa only [Complex.exp_ofReal_mul_I_re, Complex.one_re] using congrArg Complex.re hexp
  exact (ne_of_lt (neg_neg_of_pos hgap))
    ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith [Real.pi_pos])).mp hcos)

/-- An annular profile localized near the chosen total momentum can suppress
the reflected open leg while keeping the direct leg nonzero. -/
theorem exists_scalar_annular_at (c : Constants) {l : Space3} (hl : l ≠ 0) :
    ∃ z : Label, Annular (amplitude c.hbar z) ∧ ScalarOnly (amplitude c.hbar z) ∧
      amplitude c.hbar z l sc = 1 ∧ amplitude c.hbar z (-l) sc = 0 := by
  have hnorm : 0 < ‖l‖ := norm_pos_iff.mpr hl
  let b : ContDiffBump l := ⟨‖l‖ / 4, ‖l‖ / 2, by positivity, by linarith⟩
  let f : Amp := fun k a => if a = sc then (b k : ℂ) else 0
  have hscreen (k : Space3) : Screen k (f k) := by
    simp [Screen, f, sc, tt]
  have hsmooth : ContDiff ℝ ∞ (fun k => (b k : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  have hzero (k : Space3) (hk : ‖k‖ ∉ Set.Icc (‖l‖ / 2) (3 * ‖l‖ / 2)) : f k = 0 := by
    have hd : ‖l‖ / 2 ≤ dist k l := by
      by_contra! h
      rw [dist_eq_norm] at h
      have habs := abs_le.mp ((abs_norm_sub_norm_le k l).trans h.le)
      exact hk ⟨by linarith [habs.1], by linarith [habs.2]⟩
    funext a
    simp [f, b.zero_of_le_dist hd]
  have hf : Annular f := by
    refine ⟨⟨?_, ae_of_all _ hscreen⟩, ?_, ‖l‖ / 2, 3 * ‖l‖ / 2,
      by positivity, by linarith, hzero⟩
    · intro a
      by_cases ha : a = sc
      · have hc : HasCompactSupport (fun k => (b k : ℂ)) :=
          b.hasCompactSupport.comp_left Complex.ofReal_zero
        simpa only [f, ha, ite_true] using hsmooth.continuous.memLp_of_hasCompactSupport
          (μ := (volume : Measure Space3)) (p := 2) hc
      · simp [f, ha]
    · intro a m
      by_cases ha : a = sc
      · simpa only [f, ha, ite_true] using (contDiff_infty.mp hsmooth) m
      · simpa only [f, ha, ite_false] using
          (contDiff_const : ContDiff ℝ m (fun _ : Space3 => (0 : ℂ)))
  obtain ⟨z, hz⟩ := annularAmplitude_exists_label c.quantum hf hscreen
  refine ⟨z, hz ▸ hf, ?_, ?_, ?_⟩
  · rw [hz]
    exact ae_of_all _ fun k i j => by simp [f, sc, tt]
  · have hb : b l = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_self]
      exact b.rIn_pos.le)
    rw [hz]
    simp [f, hb]
  · have hb : b (-l) = 0 := by
      apply b.zero_of_le_dist
      change ‖l‖ / 2 ≤ dist (-l) l
      rw [dist_eq_norm, show -l - l = -((2 : ℝ) • l) by rw [two_smul]; abel,
        norm_neg, norm_smul]
      norm_num
      linarith
    rw [hz]
    simp [f, hb]

/-- Pointwise nonvanishing of the unfiltered mixed pair for a profile supported
on the direct side at the selected total momentum. -/
theorem closingPulse_rarePair_ne_zero (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) {k p : Space3} {i j : Axis}
    (hk : k ≠ 0) (hp : p ≠ 0) (hl : k + p ≠ 0)
    (hdirect : amplitude c.hbar z (k + p) sc ≠ 0)
    (hreflect : amplitude c.hbar z (-(k + p)) sc = 0)
    (hQ : TTproject k (Matrix.of fun a b => (k + p) a * (k + p) b) i j ≠ 0)
    (hgap : 0 < T * (‖k‖ + ‖p‖ - ‖k + p‖))
    (hshort : T * (‖k‖ + ‖p‖ - ‖k + p‖) < 2 * Real.pi) :
    rarePair c (closingPulse c T z hz) (k, p) i j ≠ 0 := by
  have hδ : ‖k‖ + ‖p‖ - ‖k + p‖ ≠ 0 :=
    (mul_ne_zero_iff.mp hgap.ne').2
  have hκ : 0 < c.kappa := by
    unfold Constants.kappa Constants.gamma
    exact Real.sqrt_pos.mpr (by positivity [c.gravity, Real.pi_pos])
  have hR : 0 < Real.sqrt (‖k‖ * ‖p‖ * ‖k + p‖) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (norm_pos_iff.mpr hk) (norm_pos_iff.mpr hp))
      (norm_pos_iff.mpr hl))
  have hden : 0 < (2 : ℝ) ^ (3/2 : ℝ) * (2 * Real.pi) ^ (3/2 : ℝ) *
      Real.sqrt (‖k‖ * ‖p‖ * ‖k + p‖) := by positivity [Real.pi_pos]
  have hcoeff := div_ne_zero (mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr hκ.ne') (Real.sqrt_pos.mpr c.quantum).ne') hQ) hden.ne'
  unfold rarePair
  dsimp only
  rw [closingPulse_openLeg_positive, closingPulse_openLeg_negative, hreflect]
  simp only [map_zero, mul_zero, zero_div, add_zero]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hcoeff) (div_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (phase_ne_of_short_gap hgap hshort)) hdirect)
    (Complex.ofReal_ne_zero.mpr hδ))

private theorem tt_continuousAt (q : Space3 × Space3) (hk : q.1 ≠ 0) (i j : Axis) :
    ContinuousAt (fun x : Space3 × Space3 =>
      TTproject x.1 (Matrix.of fun a b => (x.1 + x.2) a * (x.1 + x.2) b) i j) q := by
  have hc (a : Axis) : Continuous (fun x : Space3 => x a) := PiLp.continuous_apply 2 _ a
  have hP (a b : Axis) : ContinuousAt (fun x : Space3 × Space3 => Project x.1 a b) q := by
    simp only [Project, Matrix.of_apply]
    refine continuousAt_const.sub ((((hc a).comp continuous_fst).continuousAt.mul
      ((hc b).comp continuous_fst).continuousAt).div (continuous_fst.norm.pow 2).continuousAt ?_)
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hk)
  simp only [TTproject, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  fun_prop

private theorem closingPulse_rarePair_continuousAt (c : Constants) (T : ℝ) (z : Label)
    (hz : Annular (amplitude c.hbar z)) {q : Space3 × Space3} (hk : q.1 ≠ 0)
    (hp : q.2 ≠ 0) (hl : q.1 + q.2 ≠ 0) (hg : ‖q.1 + q.2‖ < ‖q.1‖ + ‖q.2‖)
    (i j : Axis) : ContinuousAt (fun x => rarePair c (closingPulse c T z hz) x i j) q := by
  let A (x : Space3 × Space3) := ‖x.1‖ + ‖x.2‖
  let l (x : Space3 × Space3) := x.1 + x.2
  let Q (x : Space3 × Space3) := TTproject x.1 (Matrix.of fun a b => l x a * l x b) i j
  let D (x : Space3 × Space3) := (2 : ℝ) ^ (3/2 : ℝ) * (2 * Real.pi) ^ (3/2 : ℝ) *
    Real.sqrt (‖x.1‖ * ‖x.2‖ * ‖l x‖)
  have hA : Continuous A := continuous_fst.norm.add continuous_snd.norm
  have hL : Continuous l := continuous_fst.add continuous_snd
  have hQ : ContinuousAt Q q := tt_continuousAt q hk i j
  have hroot : 0 < Real.sqrt (‖q.1‖ * ‖q.2‖ * ‖q.1 + q.2‖) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (norm_pos_iff.mpr hk) (norm_pos_iff.mpr hp))
      (norm_pos_iff.mpr hl))
  have hden : 0 < D q := by dsimp only [D, l]; positivity [Real.pi_pos]
  have hD : Continuous D := continuous_const.mul (Real.continuous_sqrt.comp
    ((continuous_fst.norm.mul continuous_snd.norm).mul hL.norm))
  have hcoef : ContinuousAt (fun x => ((-c.kappa * Real.sqrt c.hbar * Q x / D x : ℝ) : ℂ)) q :=
    Complex.continuous_ofReal.continuousAt.comp
      ((continuousAt_const.mul hQ).div hD.continuousAt hden.ne')
  have hs : Continuous (fun l : Space3 => amplitude c.hbar z l sc) := (hz.2.1 sc 0).continuous
  have hphase : Continuous cis := by unfold cis; fun_prop
  have hphaseMul (s : ℝ) {f : Space3 × Space3 → ℝ} (hf : Continuous f) :
      Continuous (fun x => cis (s * f x)) := hphase.comp (continuous_const.mul hf)
  have hminus : Continuous (fun x => ((A x - ‖l x‖ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hA.sub hL.norm)
  have hplus : Continuous (fun x => ((A x + ‖l x‖ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (hA.add hL.norm)
  have hδ : ((A q - ‖l q‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_pos.mpr hg).ne'
  have hS : ((A q + ‖l q‖ : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    dsimp only [A, l]
    have hkpos : 0 < ‖q.1‖ := norm_pos_iff.mpr hk
    positivity
  have hF₁ := ((hphaseMul (-T) hA).sub (hphaseMul (-T) hL.norm)).mul (hs.comp hL)
  have hF₂ := ((hphaseMul (-T) hA).sub (hphaseMul T hL.norm)).mul
    (Complex.continuous_conj.comp (hs.comp hL.neg))
  have h := hcoef.mul ((hF₁.continuousAt.div hminus.continuousAt hδ).add
    (hF₂.continuousAt.div hplus.continuousAt hS))
  simpa only [rarePair, closingPulse_openLeg_positive, closingPulse_openLeg_negative, A, l, Q, D,
    Pi.mul_def, Pi.div_def, Pi.add_def, Pi.sub_def, Pi.neg_def, Function.comp_def] using h

private theorem closingAxis_apply (i j : Axis) : axis i j = if j = i then 1 else 0 := by
  simp [axis, PiLp.single_apply]

/-- Every positive duration admits a forward annular scalar two-kick list
whose mixed rare-pair amplitude is nonzero on a set of positive Lebesgue measure. -/
theorem exists_closingPulse_with_rarePair (c : Constants) {T : ℝ} (hT : 0 < T) :
    ∃ (z : Label) (hz : Annular (amplitude c.hbar z)),
      ScalarOnly (amplitude c.hbar z) ∧
      0 < volume {q | rarePair c (closingPulse c T z hz) q 1 1 ≠ 0} := by
  let r := Real.pi / (2 * T)
  have hr : 0 < r := div_pos Real.pi_pos (by positivity)
  have hTr : T * (2 * r) = Real.pi := by
    dsimp only [r]
    field_simp [hT.ne']
  let k : Space3 := (3 * r) • axis 0
  let p : Space3 := (4 * r) • axis 1
  have hk : ‖k‖ = 3 * r := by
    simp [k, axis, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hp : ‖p‖ = 4 * r := by
    simp [p, axis, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have hl : ‖k + p‖ = 5 * r := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    norm_num [k, p, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, closingAxis_apply]
    ring
  have hk₀ : k ≠ 0 := norm_ne_zero_iff.mp (by rw [hk]; positivity)
  have hp₀ : p ≠ 0 := norm_ne_zero_iff.mp (by rw [hp]; positivity)
  have hl₀ : k + p ≠ 0 := norm_ne_zero_iff.mp (by rw [hl]; positivity)
  have htr : transverse k (k + p) = p := by
    have hinner : ⟪k, p⟫_ℝ = 0 := by
      simp [real_inner_sum, k, p, PiLp.smul_apply, smul_eq_mul, closingAxis_apply]
    rw [transverse, inner_add_right, hinner, add_zero, real_inner_self_eq_norm_sq,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk₀)), one_smul]
    abel
  have hQ : TTproject k (Matrix.of fun a b => (k + p) a * (k + p) b) 1 1 = 8 * r ^ 2 := by
    rw [project_rank_one k (k + p) hk₀, htr, hp]
    norm_num [Project, kr, k, p, PiLp.smul_apply, smul_eq_mul, closingAxis_apply]
    ring
  obtain ⟨z, hz, hs, hd, hneg⟩ := exists_scalar_annular_at c hl₀
  have hphase : T * (‖k‖ + ‖p‖ - ‖k + p‖) = Real.pi := by
    rw [hk, hp, hl, show 3 * r + 4 * r - 5 * r = 2 * r by ring, hTr]
  refine ⟨z, hz, hs, ?_⟩
  have hne : rarePair c (closingPulse c T z hz) (k, p) 1 1 ≠ 0 := by
    refine closingPulse_rarePair_ne_zero c T z hz hk₀ hp₀ hl₀ ?_ hneg ?_ ?_ ?_
    · rw [hd]
      exact one_ne_zero
    · rw [hQ]
      positivity
    · rw [hphase]
      exact Real.pi_pos
    · rw [hphase]
      linarith [Real.pi_pos]
  have hg : ‖k + p‖ < ‖k‖ + ‖p‖ := by
    rw [hk, hp, hl]
    linarith
  have hc : ContinuousAt (fun q => rarePair c (closingPulse c T z hz) q 1 1) (k, p) :=
    closingPulse_rarePair_continuousAt c T z hz (q := (k, p)) hk₀ hp₀ hl₀ hg 1 1
  exact Measure.measure_pos_of_mem_nhds volume (hc.eventually_ne hne)

end QG.Scalar.Fields
