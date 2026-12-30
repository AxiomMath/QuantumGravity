import QG.Scalar.BlackHoles.Barriers.RadialWaves.Barrier
import QG.Scalar.BlackHoles.Barriers.RadialWaves.ScaledKernel
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Uniqueness
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open scoped Topology ComplexConjugate

namespace QG.Scalar.Records

open QG.Scalar.Barriers

private theorem scaledDenom_re (z : ℂ) (t : ℝ) :
    ((↑(Real.exp t) : ℂ) + 2 * z).re = Real.exp t + 2 * z.re := by
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero]

private theorem scaledDenom_ne {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    (↑(Real.exp t) : ℂ) + 2 * z ≠ 0 := by
  intro he
  have hre := scaledDenom_re z t
  rw [he, Complex.zero_re] at hre
  linarith [Real.exp_pos t]

private theorem integrable_scaled_decay : Integrable (fun t : ℝ => Real.exp (-|t| / 2)) := by
  have hneg : IntegrableOn (fun t : ℝ => Real.exp (-|t| / 2)) (Set.Iic 0) := by
    refine (integrableOn_exp_mul_Iic (a := 1 / 2) (by norm_num) 0).congr_fun
      (fun t ht => ?_) measurableSet_Iic
    change Real.exp (1 / 2 * t) = Real.exp (-|t| / 2)
    rw [abs_of_nonpos ht]
    congr 1
    ring
  have hpos : IntegrableOn (fun t : ℝ => Real.exp (-|t| / 2)) (Set.Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (a := -1 / 2) (by norm_num) 0).congr_fun
      (fun t ht => ?_) measurableSet_Ioi
    change Real.exp (-1 / 2 * t) = Real.exp (-|t| / 2)
    rw [abs_of_nonneg (Set.mem_Ioi.mp ht).le]
    congr 1
    ring
  simpa only [Set.Iic_union_Ioi, integrableOn_univ] using hneg.union hpos

private theorem scaledDecay_bound {x d : ℝ} (hx : 0 < x) (t : ℝ)
    (htexp : Real.exp t ≤ d) (hxd : x ≤ d) :
    Real.exp t / d ^ 2 ≤ (1 + 1 / x ^ 2) * Real.exp (-|t|) := by
  have he := (Real.exp_pos t).le
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    calc
      _ ≤ Real.exp t / (Real.exp t) ^ 2 :=
        div_le_div_of_nonneg_left he (by positivity) (pow_le_pow_left₀ he htexp 2)
      _ = Real.exp (-t) := by
        rw [Real.exp_neg]
        field_simp
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  · rw [abs_of_neg (lt_of_not_ge ht), neg_neg]
    calc
      _ ≤ Real.exp t / x ^ 2 :=
        div_le_div_of_nonneg_left he (by positivity) (pow_le_pow_left₀ hx.le hxd 2)
      _ = (1 / x ^ 2) * Real.exp t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) he

private theorem scaledPhase_exp_bound {z : ℂ} (hz : |z.im| ≤ 1 / 8) (t : ℝ) :
    let p := 2 * Complex.I * scaledPhase z t
    ‖Complex.exp p‖ ≤ Real.exp (|t| / 2) ∧ ‖Complex.exp (-p)‖ ≤ Real.exp (|t| / 2) := by
  let p := 2 * Complex.I * scaledPhase z t
  change ‖Complex.exp p‖ ≤ _ ∧ ‖Complex.exp (-p)‖ ≤ _
  have hp : p.re = -4 * z.im * t := by
    norm_num [p, scaledPhase, Complex.mul_re, Complex.mul_im, Complex.add_im]
    ring
  have hpAbs : |p.re| ≤ |t| / 2 := calc
    _ = 4 * |z.im| * |t| := by simp [hp, abs_mul]
    _ ≤ (4 * (1 / 8)) * |t| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num)) (abs_nonneg _)
    _ = _ := by ring
  simp only [Complex.norm_exp, Real.exp_le_exp, Complex.neg_re]
  exact ⟨(le_abs_self _).trans hpAbs, (neg_le_abs _).trans hpAbs⟩

private theorem scaledWeight_bound (a c : ℝ) {x : ℝ} (hx : 0 < x) {z : ℂ}
    (hz : x / 2 < z.re) (hzNorm : ‖z‖ ≤ x + 1) (t : ℝ) :
    ‖scaledWeight a c z t‖ ≤
      ((1 + 1 / x ^ 2) * (‖a‖ + ‖c‖ * ((x + 1) / x))) * Real.exp (-|t|) := by
  let w : ℂ := ↑(Real.exp t) + 2 * z
  let d : ℝ := ‖w‖
  have hreal : Real.exp t + 2 * z.re ≤ d := (scaledDenom_re z t) ▸ Complex.re_le_norm w
  have hdt : Real.exp t ≤ d := by linarith
  have hdx : x ≤ d := by linarith [Real.exp_pos t]
  have hd : 0 < d := hx.trans_le hdx
  have hw : w ≠ 0 := scaledDenom_ne (by linarith) t
  have hsplit : scaledWeight a c z t =
      ((↑(Real.exp t) : ℂ) / (2 * Complex.I * w ^ 2)) * ((a : ℂ) + c * (z / w)) := by
    change ((↑(Real.exp t) : ℂ) / (2 * Complex.I)) * (a / w ^ 2 + c * z / w ^ 3) = _
    field_simp [hw, Complex.I_ne_zero]
  have hlead : ‖(↑(Real.exp t) : ℂ) / (2 * Complex.I * w ^ 2)‖ ≤ Real.exp t / d ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le]
    exact div_le_div_of_nonneg_left (Real.exp_pos t).le (by positivity)
      (by change d ^ 2 ≤ 2 * d ^ 2; nlinarith [sq_nonneg d])
  have hzw : ‖z / w‖ ≤ (x + 1) / x := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) hx hdx).trans
      (div_le_div_of_nonneg_right hzNorm hx.le)
  have hcoef : ‖(a : ℂ) + c * (z / w)‖ ≤ ‖a‖ + ‖c‖ * ((x + 1) / x) := calc
    _ ≤ ‖(a : ℂ)‖ + ‖(c : ℂ) * (z / w)‖ := norm_add_le _ _
    _ ≤ _ := by
      simpa only [Complex.norm_real, norm_mul] using
        add_le_add_right (mul_le_mul_of_nonneg_left hzw (norm_nonneg c)) ‖a‖
  rw [hsplit, norm_mul]
  calc
    _ ≤ ((1 + 1 / x ^ 2) * Real.exp (-|t|)) * (‖a‖ + ‖c‖ * ((x + 1) / x)) :=
      mul_le_mul (hlead.trans (scaledDecay_bound hx t hdt hdx)) hcoef (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The local strip estimate with its explicit, decreasing dependence on the positive real centre. -/
private theorem scaledKernel_bound_explicit (a c : ℝ) {x : ℝ} (hx : 0 < x) :
    let U : Set ℂ := {z | x / 2 < z.re ∧ |z.im| < 1 / 8 ∧ ‖z‖ < x + 1}
    let C := (1 + 1 / x ^ 2) * (‖a‖ + ‖c‖ * ((x + 1) / x))
    let m := fun t : ℝ => (2 * C) * Real.exp (-|t| / 2)
    Continuous m ∧ Integrable m ∧ (∀ t, 0 ≤ m t) ∧
      ∀ z ∈ U, ∀ t q, ‖scaledKernel a c z t q‖ ≤ m t * ‖q‖ := by
  let C := (1 + 1 / x ^ 2) * (‖a‖ + ‖c‖ * ((x + 1) / x))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨by fun_prop, integrable_scaled_decay.const_mul _, fun t => by positivity, ?_⟩
  intro z hz t q
  let p := 2 * Complex.I * scaledPhase z t
  let b := scaledWeight a c z t
  let r := Real.exp (|t| / 2)
  have hr : 1 ≤ r := Real.one_le_exp (by positivity)
  have hb : ‖b‖ ≤ C * Real.exp (-|t|) := scaledWeight_bound a c hx hz.1 hz.2.2.le t
  obtain ⟨hp, hn⟩ := scaledPhase_exp_bound hz.2.1.le t
  have hmix {s u v : ℂ} (hs : ‖Complex.exp s‖ ≤ r) (hu : ‖u‖ ≤ ‖q‖) (hv : ‖v‖ ≤ ‖q‖) :
      ‖u + Complex.exp s * v‖ ≤ 2 * r * ‖q‖ := calc
    _ ≤ ‖u‖ + ‖Complex.exp s * v‖ := norm_add_le _ _
    _ ≤ r * ‖q‖ + r * ‖q‖ := by
      rw [norm_mul]
      exact add_le_add (hu.trans (le_mul_of_one_le_left (norm_nonneg q) hr))
        (mul_le_mul hs hv (norm_nonneg _) (by positivity))
    _ = _ := by ring
  have hexp : Real.exp (-|t|) * r = Real.exp (-|t| / 2) := by
    dsimp only [r]
    rw [← Real.exp_add]
    congr 1
    ring
  have hprod {u : ℂ} (hu : ‖u‖ ≤ 2 * r * ‖q‖) :
      ‖b‖ * ‖u‖ ≤ (2 * C * Real.exp (-|t| / 2)) * ‖q‖ := calc
    _ ≤ (C * Real.exp (-|t|)) * (2 * r * ‖q‖) :=
      mul_le_mul hb hu (norm_nonneg _) (by positivity)
    _ = 2 * C * (Real.exp (-|t|) * r) * ‖q‖ := by ring
    _ = _ := by rw [hexp]
  change ‖(b * (q.1 + Complex.exp (-p) * q.2), -b * (Complex.exp p * q.1 + q.2))‖ ≤ _
  apply norm_prod_le_iff.mpr
  constructor
  · simpa only [norm_mul] using hprod (hmix hn (norm_fst_le q) (norm_snd_le q))
  · simpa only [norm_mul, norm_neg, add_comm (Complex.exp p * q.1)] using
      hprod (hmix hp (norm_snd_le q) (norm_fst_le q))


private def frequencyRegion (x : ℝ) : Set ℂ :=
  {z | x / 2 < z.re ∧ |z.im| < 1 / 8 ∧ ‖z‖ < x + 1}

private def frequencyMajorant (a c x t : ℝ) : ℝ :=
  2 * ((1 + 1 / x ^ 2) * (‖a‖ + ‖c‖ * ((x + 1) / x))) * Real.exp (-|t| / 2)

private theorem frequencyMajorant_le (a c : ℝ) {b x : ℝ} (hb : 0 < b) (hbx : b ≤ x)
    (t : ℝ) : frequencyMajorant a c x t ≤ frequencyMajorant a c b t := by
  have hx := hb.trans_le hbx
  have hsq : 1 / x ^ 2 ≤ 1 / b ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hb) (pow_le_pow_left₀ hb.le hbx 2)
  have hfrac : (x + 1) / x ≤ (b + 1) / b := by
    rw [add_div, add_div, div_self hx.ne', div_self hb.ne']
    exact add_le_add_right (div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) hb hbx) 1
  unfold frequencyMajorant
  gcongr

private theorem scaledKernel_on_with_majorant (a c : ℝ) {b x : ℝ} (hb : 0 < b) (hbx : b ≤ x) :
    KernelOn (scaledKernel a c) (frequencyRegion x) (frequencyMajorant a c b) := by
  obtain ⟨hc, hi, hp, _⟩ := scaledKernel_bound_explicit a c hb
  obtain ⟨_, _, _, hbound⟩ := scaledKernel_bound_explicit a c (hb.trans_le hbx)
  have hopen : IsOpen (frequencyRegion x) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_im.abs continuous_const).inter
        (isOpen_lt continuous_norm continuous_const))
  have hz (z : ℂ) (hz : z ∈ frequencyRegion x) : 0 < z.re := by
    have := hz.1
    linarith
  refine ⟨hopen, hc, hi, hp, ?_, fun z h _ hf => scaledKernel_continuous a c (hz z h) hf,
    fun t z h _ hf => scaledKernel_diff a c t (hz z h) hf, ?_⟩
  · intro z hz t q
    exact (hbound z hz t q).trans
      (mul_le_mul_of_nonneg_right (frequencyMajorant_le a c hb hbx t) (norm_nonneg q))
  · intro z _ t f y hf
    have h₁ : HasSum (fun n => (f n).1) y.1 :=
      hf.map (ContinuousLinearMap.fst ℂ ℂ ℂ) continuous_fst
    have h₂ : HasSum (fun n => (f n).2) y.2 :=
      hf.map (ContinuousLinearMap.snd ℂ ℂ ℂ) continuous_snd
    let p := 2 * Complex.I * scaledPhase z t
    let w := scaledWeight a c z t
    exact ((h₁.add (h₂.mul_left (Complex.exp (-p)))).mul_left w).prodMk
      (((h₁.mul_left (Complex.exp p)).add h₂).mul_left (-w))

private theorem frequency_disk_subset {b x : ℝ} (hb : 0 < b) (hbx : b ≤ x) :
    closedBall (x : ℂ) (min (b / 4) (1 / 16)) ⊆ frequencyRegion x := by
  intro z hz
  have hd : ‖z - (x : ℂ)‖ ≤ min (b / 4) (1 / 16) := by
    simpa only [mem_closedBall, dist_eq_norm] using hz
  have hRe := (Complex.abs_re_le_norm (z - (x : ℂ))).trans (hd.trans (min_le_left _ _))
  have hIm := (Complex.abs_im_le_norm (z - (x : ℂ))).trans (hd.trans (min_le_right _ _))
  have hnorm := (norm_sub_norm_le z (x : ℂ)).trans (hd.trans (min_le_right _ _))
  rw [Complex.sub_re, Complex.ofReal_re, abs_le] at hRe
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at hIm
  rw [Complex.norm_real, Real.norm_of_nonneg (hb.trans_le hbx).le] at hnorm
  exact ⟨by linarith [hRe.1], by linarith, by linarith⟩

theorem amplitudeA_deriv_uniform (s : Species) (l : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ b, ‖deriv (amplitudeA s l) x‖ ≤ C := by
  let a := centrifugal l
  let c := radialCorrection s
  let M := ∫ t, frequencyMajorant a c b t
  let r := min (b / 4) (1 / 16)
  let E (z : ℂ) := (exitWave (scaledKernel a c) incidentPair z).1
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  refine ⟨Real.exp M / r, by positivity, ?_⟩
  intro x hx
  let k := (x : ℂ)
  have hker := scaledKernel_on_with_majorant a c hb hx
  have hd : DifferentiableOn ℂ E (frequencyRegion x) := (exitWave_diff hker norm_incidentPair).fst
  have hsub : closedBall k r ⊆ frequencyRegion x := frequency_disk_subset hb hx
  have hdisk : DiffContOnCl ℂ E (ball k r) :=
    (hd.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
  have hk : k ∈ frequencyRegion x := hsub (mem_closedBall_self hr.le)
  have hreal : HasDerivAt (amplitudeA s l) (deriv E k) x :=
    ((hd.differentiableAt (hker.isOpen.mem_nhds hk)).hasDerivAt.comp_ofReal)
  rw [hreal.deriv]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdisk fun z hz => ?_
  have hz' := hsub (sphere_subset_closedBall hz)
  refine (norm_fst_le _).trans ?_
  exact le_of_tendsto' (continuous_norm.continuousAt.tendsto.comp
    (series_out hker norm_incidentPair hz')) (series_norm hker norm_incidentPair hz')

private theorem normSq_hasDerivAt {v : ℝ → ℂ} {v' : ℂ} {x : ℝ} (hv : HasDerivAt v v' x) :
    HasDerivAt (fun y => Complex.normSq (v y)) (2 * (v' * conj (v x)).re) x := by
  have hRe : HasDerivAt (fun y => (v y).re) v'.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hv
  have hIm : HasDerivAt (fun y => (v y).im) v'.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hv
  convert (hRe.mul hRe).add (hIm.mul hIm) using 1
  · rfl
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

theorem canonical_transmission_deriv_uniform (s : Species) (l : ℕ) (hs : validMode s l)
    {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ b, ‖deriv (Γ barrierAt s l) x‖ ≤ C := by
  obtain ⟨C, hC, hA⟩ := amplitudeA_deriv_uniform s l hb
  refine ⟨2 * C, by positivity, ?_⟩
  intro x hx
  have hx₀ := hb.trans_le hx
  let A := amplitudeA s l
  have hAn : 1 ≤ ‖A x‖ := one_le_A barrierAt hs hx₀
  have hAne : A x ≠ 0 := A_ne_zero barrierAt hs hx₀
  have hAd : HasDerivAt A (deriv A x) x :=
    (((amplitude_smooth s l 1).1.differentiableOn (by norm_num)).differentiableAt
      (lt_mem_nhds hx₀)).hasDerivAt
  have hΓ := normSq_hasDerivAt (hAd.inv hAne)
  have heq : Γ barrierAt s l = (fun y => Complex.normSq (A⁻¹ y)) := by
    funext y
    exact Complex.sq_norm _
  rw [heq, hΓ.deriv, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj, norm_div, norm_neg, norm_pow, Pi.inv_apply, norm_inv]
  have hpow : 1 ≤ ‖A x‖ ^ 2 := by nlinarith
  exact (mul_le_mul (div_le_self (norm_nonneg _) hpow) (inv_le_one_of_one_le₀ hAn)
    (by positivity) (norm_nonneg _)).trans (by simpa only [mul_one] using hA x hx)

/-- Every barrier carries the same normalized Jost amplitudes at positive frequencies. -/
theorem transmission_deriv_uniform (F : Barrier) (s : Species) (l : ℕ) (hs : validMode s l)
    {b : ℝ} (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ b, ‖deriv (Γ F s l) x‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := canonical_transmission_deriv_uniform s l hs hb
  refine ⟨C, hC, fun x hx => ?_⟩
  have hEq : Γ F s l =ᶠ[𝓝 x] Γ barrierAt s l := by
    filter_upwards [lt_mem_nhds (hb.trans_le hx)] with y hy
    change ‖(F.A s l y)⁻¹‖ ^ 2 = ‖(barrierAt.A s l y)⁻¹‖ ^ 2
    rw [(barrier_unique F barrierAt hs hy).1]
  rw [hEq.deriv_eq]
  exact hbound x hx


end QG.Scalar.Records
