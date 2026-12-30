import QG.Scalar.Measurements.Area.Modular.AreaReflectedLogitEnergy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Asymptotics

/-! Smooth joins and the reciprocal radius chart for signed-line reflection. -/

noncomputable section

open Filter MeasureTheory Set Asymptotics QG.ScalarModel QG.ScalarModel.Null
open scoped Topology ContDiff ComplexConjugate

namespace QG.Scalar.Laboratory

private theorem areaReflected_eq_const_at_left {a b R : ℝ} (hab : a < b)
    {q : ℝ → ℝ} (hSupp : ∀ t, R < |t| → q t = 0) :
    areaReflectedLogitProfile a b q =ᶠ[𝓝 a] fun _ => q 0 := by
  have hrat : ContinuousAt (fun r : ℝ => (r-a)/(r-b)) a :=
    (continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr hab.ne)
  have hlt : ∀ᶠ r in 𝓝 a, (r-a)/(r-b) < Real.exp (-R) :=
    hrat.eventually_lt continuousAt_const (by simpa using Real.exp_pos (-R))
  filter_upwards [hlt, Iio_mem_nhds hab] with r hr hb
  change r < b at hb
  by_cases he : r ∈ Iio a ∪ Ioi b
  · have ha : r < a := he.elim id (fun he => False.elim (hb.not_gt he))
    have hpos : 0 < (r-a)/(r-b) := div_pos_of_neg_of_neg (sub_neg.mpr ha) (sub_neg.mpr hb)
    have hlog := Real.log_lt_log hpos hr
    rw [Real.log_exp] at hlog
    have hR : R < |Real.log ((r-a)/(r-b))| := by
      linarith [neg_le_abs (Real.log ((r-a)/(r-b)))]
    simp only [areaReflectedLogitProfile, ite_eq_left he, hSupp _ hR, sub_zero]
  · simp only [areaReflectedLogitProfile, ite_eq_right he, sub_zero]

private theorem areaReflected_eq_const_at_right {a b R : ℝ} (hab : a < b)
    {q : ℝ → ℝ} (hSupp : ∀ t, R < |t| → q t = 0) :
    areaReflectedLogitProfile a b q =ᶠ[𝓝 b] fun _ => q 0 := by
  have hrat : ContinuousAt (fun r : ℝ => (r-b)/(r-a)) b :=
    (continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr hab.ne.symm)
  have hlt : ∀ᶠ r in 𝓝 b, (r-b)/(r-a) < Real.exp (-R) :=
    hrat.eventually_lt continuousAt_const (by simpa using Real.exp_pos (-R))
  filter_upwards [hlt, Ioi_mem_nhds hab] with r hr ha
  change a < r at ha
  by_cases he : r ∈ Iio a ∪ Ioi b
  · have hb : b < r := he.elim (fun he => False.elim (ha.not_gt he)) id
    have hpos : 0 < (r-b)/(r-a) := div_pos (sub_pos.mpr hb) (sub_pos.mpr ha)
    have hlog := Real.log_lt_log hpos hr
    rw [Real.log_exp, ← inv_div, Real.log_inv] at hlog
    have hR : R < |Real.log ((r-a)/(r-b))| := by
      linarith [le_abs_self (Real.log ((r-a)/(r-b)))]
    simp only [areaReflectedLogitProfile, ite_eq_left he, hSupp _ hR, sub_zero]
  · simp only [areaReflectedLogitProfile, ite_eq_right he, sub_zero]

private theorem areaReflected_contDiffAt_exterior {a b r : ℝ} (hab : a < b)
    (hr : r ∈ Iio a ∪ Ioi b) {q : ℝ → ℝ} {n : ℕ∞ω} (hq : ContDiff ℝ n q) :
    ContDiffAt ℝ n (areaReflectedLogitProfile a b q) r := by
  have hra : r ≠ a := hr.elim (fun h => (show r < a from h).ne)
    (fun h => (hab.trans (show b < r from h)).ne')
  have hrb : r ≠ b := hr.elim (fun h => ((show r < a from h).trans hab).ne)
    (fun h => (show b < r from h).ne')
  have hrat : ContDiffAt ℝ n (fun z : ℝ => (z-a)/(z-b)) r :=
    (contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.sub contDiffAt_const) (sub_ne_zero.mpr hrb)
  have hlog := (Real.contDiffAt_log.mpr
    (div_ne_zero (sub_ne_zero.mpr hra) (sub_ne_zero.mpr hrb))).comp r hrat
  have hc : ContDiffAt ℝ n (fun z : ℝ => q 0 - q (Real.log ((z-a)/(z-b)))) r :=
    contDiffAt_const.sub (hq.contDiffAt.comp r hlog)
  refine hc.congr_of_eventuallyEq ?_
  exact Filter.mem_of_superset ((isOpen_Iio.union isOpen_Ioi).mem_nhds hr) fun z hz => by
    change areaReflectedLogitProfile a b q z = q 0 - q (Real.log ((z-a)/(z-b)))
    simp only [areaReflectedLogitProfile, ite_eq_left hz]

/-- A compactly supported logit profile joins smoothly across both
spatial endpoints after reflection in the signed-line coordinate. -/
theorem areaReflectedLogitProfile_contDiff {a b R : ℝ} (hab : a < b)
    {q : ℝ → ℝ} {n : ℕ∞ω} (hq : ContDiff ℝ n q) (hSupp : ∀ t, R < |t| → q t = 0) :
    ContDiff ℝ n (areaReflectedLogitProfile a b q) := by
  apply contDiff_iff_contDiffAt.mpr
  intro r
  rcases lt_trichotomy r a with ha | rfl | ha
  · exact areaReflected_contDiffAt_exterior hab (Or.inl ha) hq
  · exact contDiffAt_const.congr_of_eventuallyEq (areaReflected_eq_const_at_left hab hSupp)
  · rcases lt_trichotomy r b with hb | rfl | hb
    · have hc : ContDiffAt ℝ n (fun _ : ℝ => q 0) r := contDiffAt_const
      refine hc.congr_of_eventuallyEq ?_
      exact Filter.mem_of_superset (Ioo_mem_nhds ha hb) fun z hz => by
        change areaReflectedLogitProfile a b q z = q 0
        change a < z ∧ z < b at hz
        simp [areaReflectedLogitProfile, not_lt_of_ge hz.1.le, not_lt_of_ge hz.2.le]
    · exact contDiffAt_const.congr_of_eventuallyEq (areaReflected_eq_const_at_right hab hSupp)
    · exact areaReflected_contDiffAt_exterior hab (Or.inr hb) hq

private def areaReflectedLogitReciprocal (a b : ℝ) (q : ℝ → ℝ) (u : ℝ) : ℝ :=
  q 0 - q (Real.log ((1-a*u)/(1-b*u)))

private theorem areaReflectedLogitReciprocal_eq {a b r : ℝ} (hab : a < b) (q : ℝ → ℝ)
    (hr : r ∈ Iio a ∪ Ioi b) (hne : r ≠ 0) :
    areaReflectedLogitProfile a b q r = areaReflectedLogitReciprocal a b q r⁻¹ := by
  have hrb : r ≠ b := hr.elim
    (fun h => ((show r < a from h).trans hab).ne)
    (fun h => (show b < r from h).ne')
  rw [areaReflectedLogitProfile, ite_eq_left hr, areaReflectedLogitReciprocal]
  congr 2
  field_simp [hne, sub_ne_zero.mpr hrb]

private theorem areaReflectedLogitReciprocal_contDiffAt (a b : ℝ) {q : ℝ → ℝ}
    {n : ℕ∞ω} (hq : ContDiff ℝ n q) :
    ContDiffAt ℝ n (areaReflectedLogitReciprocal a b q) 0 := by
  have hc (r : ℝ) : ContDiffAt ℝ n (fun u : ℝ => 1-r*u) 0 :=
    contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)
  have hrat : ContDiffAt ℝ n (fun u : ℝ => (1-a*u)/(1-b*u)) 0 :=
    (hc a).div (hc b) (by norm_num)
  have hlog := (Real.contDiffAt_log.mpr (by norm_num :
    ((1-a*(0 : ℝ))/(1-b*(0 : ℝ))) ≠ 0)).comp 0 hrat
  exact contDiffAt_const.sub (hq.contDiffAt.comp 0 hlog)

/-- The affine representative tends to zero at both ends of the signed
line, since the reciprocal radius chart is smooth through infinity. -/
theorem areaReflectedLogitProfile_tendsto_zero {a b : ℝ} (hab : a < b)
    {q : ℝ → ℝ} (hq : Continuous q) :
    Tendsto (areaReflectedLogitProfile a b q) atTop (𝓝 0) ∧
      Tendsto (areaReflectedLogitProfile a b q) atBot (𝓝 0) := by
  have hratio : ContinuousAt (fun u : ℝ => (1-a*u)/(1-b*u)) 0 := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    norm_num
  have hlog : ContinuousAt (fun u : ℝ => Real.log ((1-a*u)/(1-b*u))) 0 :=
    ContinuousAt.comp (f := fun u : ℝ => (1-a*u)/(1-b*u))
      (Real.continuousAt_log (by norm_num : ((1-a*(0 : ℝ))/(1-b*(0 : ℝ))) ≠ 0)) hratio
  have h : Tendsto (areaReflectedLogitReciprocal a b q) (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt (areaReflectedLogitReciprocal a b q) 0 :=
      continuousAt_const.sub (hq.continuousAt.comp hlog)
    simpa only [ContinuousAt, areaReflectedLogitReciprocal, mul_zero, sub_zero, div_one,
      Real.log_one, sub_self] using hcont
  constructor
  · refine (h.comp tendsto_inv_atTop_zero).congr' ?_
    filter_upwards [eventually_gt_atTop (max b 0)] with r hr
    exact (areaReflectedLogitReciprocal_eq hab q (Or.inr ((le_max_left _ _).trans_lt hr))
      ((le_max_right _ _).trans_lt hr).ne').symm
  · refine (h.comp tendsto_inv_atBot_zero).congr' ?_
    filter_upwards [eventually_lt_atBot (min a 0)] with r hr
    exact (areaReflectedLogitReciprocal_eq hab q (Or.inl (hr.trans_le (min_le_left _ _)))
      (hr.trans_le (min_le_right _ _)).ne).symm

private theorem areaReflectedLogit_tail {a b : ℝ} (hab : a < b) {q : ℝ → ℝ}
    (hq : ContDiff ℝ 1 q) {l : Filter ℝ} (hInv : Tendsto (fun r : ℝ => r⁻¹) l (𝓝 0))
    (hExt : ∀ᶠ r in l, r ∈ Iio a ∪ Ioi b ∧ r ≠ 0) :
    (areaReflectedLogitProfile a b q =O[l] fun r => r⁻¹) ∧
      (deriv (areaReflectedLogitProfile a b q) =O[l] fun r => (r^2)⁻¹) := by
  let G := areaReflectedLogitReciprocal a b q
  have hc : ContDiffAt ℝ 1 G 0 := areaReflectedLogitReciprocal_contDiffAt a b hq
  have hz : G 0 = 0 := by simp [G, areaReflectedLogitReciprocal]
  have hdec := hc.differentiableAt_one.hasDerivAt.isBigO_sub.comp_tendsto hInv
  have hE : (fun r : ℝ => G r⁻¹) =ᶠ[l] areaReflectedLogitProfile a b q :=
    hExt.mono fun r hr => (areaReflectedLogitReciprocal_eq hab q hr.1 hr.2).symm
  have hf : (fun r : ℝ => G r⁻¹) =O[l] fun r => r⁻¹ := by
    simpa only [Function.comp_def, hz, sub_zero] using hdec
  refine ⟨hf.congr' hE EventuallyEq.rfl, ?_⟩
  have hdC : ContinuousAt (deriv G) 0 :=
    (hc.derivWithin (m := 0) (by norm_num)).continuousAt
  have hbound : (fun r : ℝ => deriv G r⁻¹) =O[l] (fun _ => (1 : ℝ)) :=
    (hdC.tendsto.comp hInv).isBigO_one ℝ
  have hsame : (fun r : ℝ => deriv G r⁻¹ * -(r^2)⁻¹) =ᶠ[l]
      deriv (areaReflectedLogitProfile a b q) := by
    filter_upwards [hExt, hInv.eventually (hc.eventually (by simp))] with r hr hg
    have he : (G ∘ Inv.inv) =ᶠ[𝓝 r] areaReflectedLogitProfile a b q :=
      Filter.mem_of_superset (((isOpen_Iio.union isOpen_Ioi).inter
        isOpen_compl_singleton).mem_nhds (show r ∈ (Iio a ∪ Ioi b) ∩ ({0} : Set ℝ)ᶜ from hr))
        fun z hz => (areaReflectedLogitReciprocal_eq hab q hz.1 hz.2).symm
    exact (hg.differentiableAt_one.hasDerivAt.comp r (hasDerivAt_inv hr.2)).deriv.symm.trans he.deriv_eq
  have hpower : (fun r : ℝ => -(r^2)⁻¹) =O[l] fun r => (r^2)⁻¹ :=
    (isBigO_refl (fun r : ℝ => (r^2)⁻¹) l).neg_left
  have hmul : (fun r : ℝ => deriv G r⁻¹ * -(r^2)⁻¹) =O[l] fun r => (r^2)⁻¹ := by
    simpa only [one_mul] using hbound.mul hpower
  exact hmul.congr' hsame EventuallyEq.rfl

private theorem areaInvPow_integrableAt (n : ℕ) [n.AtLeastTwo] :
    IntegrableAtFilter (fun r : ℝ => (r^n)⁻¹) atTop volume ∧
      IntegrableAtFilter (fun r : ℝ => (r^n)⁻¹) atBot volume := by
  have hn : 1 < n := Nat.lt_of_lt_of_le (by norm_num : 1 < 2) (Nat.AtLeastTwo.prop (n := n))
  have hm : -(n : ℝ) < -1 := neg_lt_neg (by exact_mod_cast hn)
  have hi : IntegrableOn (fun r : ℝ => (r^n)⁻¹) (Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt hm zero_lt_one).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    rw [Real.rpow_neg (zero_le_one.trans (show 1 < r from hr).le), Real.rpow_natCast]
  refine ⟨⟨Ioi 1, Ioi_mem_atTop 1, hi⟩, ⟨Iio (-1), Iio_mem_atBot (-1), ?_⟩⟩
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (f := fun r : ℝ => (r^n)⁻¹) (s := Ioi 1)
  have hcom : IntegrableOn (fun r : ℝ => ((-r)^n)⁻¹) (Iio (-1)) := by
    have hS : (fun r : ℝ => -r) ⁻¹' Ioi 1 = Iio (-1) := by
      ext r
      simp [lt_neg]
    simpa only [hS, Function.comp_def] using hneg.2 hi
  refine hcom.mono' (by fun_prop) ((ae_restrict_mem measurableSet_Iio).mono fun r hr => ?_)
  have hr' : r ≤ 0 := (show r < (-1 : ℝ) from hr).le.trans (by norm_num)
  simp only [Real.norm_eq_abs, abs_inv, abs_pow, abs_of_nonpos hr', le_refl]

/-- The reflected normalized profile lies in the line Fourier domain for
every compactly supported C¹ logit profile. -/
theorem areaReflectedLogitProfile_lineData {a b R : ℝ} (hab : a < b)
    {q : ℝ → ℝ} (hq : ContDiff ℝ 1 q) (hSupp : ∀ t, R < |t| → q t = 0) :
    let f := areaReflectedLogitProfile a b q
    ContDiff ℝ 1 f ∧ MemLp f 2 volume ∧ MemLp (deriv f) 2 volume ∧
      Integrable (deriv f) ∧ Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) := by
  let f := areaReflectedLogitProfile a b q
  have hc := areaReflectedLogitProfile_contDiff hab hq hSupp
  have hdc := hc.continuous_deriv_one
  have htop : ∀ᶠ r : ℝ in atTop, r ∈ Iio a ∪ Ioi b ∧ r ≠ 0 :=
    (eventually_gt_atTop (max b 0)).mono fun r hr =>
      ⟨Or.inr ((le_max_left _ _).trans_lt hr), ((le_max_right _ _).trans_lt hr).ne'⟩
  have hbot : ∀ᶠ r : ℝ in atBot, r ∈ Iio a ∪ Ioi b ∧ r ≠ 0 :=
    (eventually_lt_atBot (min a 0)).mono fun r hr =>
      ⟨Or.inl (hr.trans_le (min_le_left _ _)), (hr.trans_le (min_le_right _ _)).ne⟩
  obtain ⟨hfT, hdT⟩ := areaReflectedLogit_tail hab hq tendsto_inv_atTop_zero htop
  obtain ⟨hfB, hdB⟩ := areaReflectedLogit_tail hab hq tendsto_inv_atBot_zero hbot
  have h2 := areaInvPow_integrableAt 2
  have h4 := areaInvPow_integrableAt 4
  have hfi : Integrable (fun r => f r ^ 2) := by
    have hfC : Continuous (fun r => f r ^ 2) := hc.continuous.pow 2
    apply hfC.locallyIntegrable.integrable_of_isBigO_atBot_atTop _ h2.2 _ h2.1
    · simpa only [inv_pow] using hfB.pow 2
    · simpa only [inv_pow] using hfT.pow 2
  have hdi : Integrable (fun r => deriv f r ^ 2) := by
    have hdC : Continuous (fun r => deriv f r ^ 2) := hdc.pow 2
    apply hdC.locallyIntegrable.integrable_of_isBigO_atBot_atTop _ h4.2 _ h4.1
    · simpa only [inv_pow, ← pow_mul, Nat.reduceMul] using hdB.pow 2
    · simpa only [inv_pow, ← pow_mul, Nat.reduceMul] using hdT.pow 2
  exact ⟨hc, (memLp_two_iff_integrable_sq hc.continuous.aestronglyMeasurable).2 hfi,
    (memLp_two_iff_integrable_sq hdc.aestronglyMeasurable).2 hdi,
    hdc.locallyIntegrable.integrable_of_isBigO_atBot_atTop hdB h2.2 hdT h2.1,
    areaReflectedLogitProfile_tendsto_zero hab hq.continuous⟩

open private transform1_zero from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

/-- Smooth logit profiles on finitely many scalar modes give the
zero-bracket signed-line labels without additional Fourier-domain or
summability premises. -/
theorem areaReflectedScalar_shearGram_of_smooth_finite {I : Band} {q Y : Profile}
    (hY : smoothList Y I.range) (J : Finset ModeIndex)
    (hOff : ∀ j ∉ J, q j = 0) (R : ℝ)
    (hq : ∀ j, j.type = .scalar → ContDiff ℝ 1 (q j))
    (hSupp : ∀ j, j.type = .scalar → ∀ t, R < |t| → q j t = 0) :
    (shearGram (areaReflectedScalarProfiles I q) (transformShape Y)).im = 0 := by
  have hAB : I.A < I.B := by unfold Band.A Band.B; linarith [I.inside.1]
  refine areaReflectedScalar_shearGram_im_zero hY
    (fun j hj => areaReflectedLogitProfile_lineData hAB (hq j hj) (hSupp j hj)) ?_
  let K := fun j => ∫ ξ in Ioi (0 : ℝ), (ξ : ℂ) *
    conj (transform1 (areaReflectedScalarProfiles I q j) ξ) *
    transform1 (transformShape Y j) ξ
  have hK (j : ModeIndex) (hj : j ∉ J) : K j = 0 := by
    have hzero : areaReflectedScalarProfiles I q j = 0 := by
      by_cases hs : j.type = .scalar
      · simp only [areaReflectedScalarProfiles, hs, ite_true, hOff _ hj]
        funext t
        simp [areaReflectedLogitProfile]
      · simp [areaReflectedScalarProfiles, hs]
    simp [K, hzero, transform1_zero]
  exact summable_of_ne_finset_zero hK

end QG.Scalar.Laboratory
