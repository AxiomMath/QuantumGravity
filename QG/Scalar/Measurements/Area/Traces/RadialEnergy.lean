import QG.Scalar.Measurements.Area.Traces.RadialGram
import QG.Scalar.Measurements.Area.Focusing.FlatConePairing
import QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

/-! Energy transport under a degree-lowering transform on the whole radial ray. -/

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Area.Cone
open ScalarModel ScalarModel.Null QG.Scalar.Laboratory

def degreeDensity (k : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv f t)^2 + (k : ℝ)*((k : ℝ)+1)*(f t/t)^2

def degreeEnergy (k : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), degreeDensity k f t

/-- Radial data stable under lowering. This includes compact band profiles and
their tensor primitives with an uncut reciprocal exterior tail. -/
structure RadialEnergyData (k : ℕ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 1 f (Ioi 0)
  tip : ∃ a > 0, ∃ C ≥ 0, ∀ t ∈ Ioo 0 a, ‖f t‖ ≤ C*t^(k+1)
  tail : ∃ b > 0, ∃ D : ℝ, ∀ t > b, f t = D/t
  derivSq : IntegrableOn (fun t => (deriv f t)^2) (Ioi 0)

private theorem integrableOn_ray {g : ℝ → ℝ} {a b C D s : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hs : s < -1)
    (hc : ContinuousOn g (Ioi 0))
    (hTip : ∀ t ∈ Ioo 0 a, ‖g t‖ ≤ C)
    (hTail : ∀ t > b, g t = D*t^s) : IntegrableOn g (Ioi 0) := by
  have htip : IntegrableOn g (Ioo 0 a) := by
    have hi : IntegrableOn (fun _ : ℝ => C) (Ioo 0 a) :=
      integrableOn_const (by simp [Real.volume_Ioo])
    apply hi.mono' (hc.mono Ioo_subset_Ioi_self |>.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    exact hTip t ht
  have hcmid : ContinuousOn g (Icc a b) := hc.mono (fun _ ht => ha.trans_le ht.1)
  have hmid := hcmid.integrableOn_compact (μ := volume) isCompact_Icc
  have htail : IntegrableOn g (Ioi b) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt hs (ha.trans_le hab)).const_mul D)
      (fun t ht => (hTail t ht).symm) measurableSet_Ioi
  apply ((htip.union hmid).union htail).mono_set
  intro t ht
  by_cases ht₁ : t < a
  · exact Or.inl (Or.inl ⟨ht, ht₁⟩)
  by_cases ht₂ : t ≤ b
  · exact Or.inl (Or.inr ⟨le_of_not_gt ht₁, ht₂⟩)
  · exact Or.inr (lt_of_not_ge ht₂)

private theorem reciprocal_pow_integral (k : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi r, (1 : ℝ)/t^(k+2)) = 1/((k : ℝ)+1)/r^(k+1) := by
  have hs : -(↑(k+2) : ℝ) < -1 := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := integral_Ioi_rpow_of_lt hs hr
  have hfun (t : ℝ) (ht : t ∈ Ioi r) : t ^ (-(↑(k+2) : ℝ)) = 1/t^(k+2) := by
    rw [Real.rpow_neg (hr.trans ht).le, Real.rpow_natCast, one_div]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun] at h
  rw [h, show -(↑(k+2) : ℝ)+1 = -(↑(k+1) : ℝ) by push_cast; ring,
    Real.rpow_neg hr.le, Real.rpow_natCast]
  have hne : (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hne, hr.ne']

private def moment (k : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ := f t/t^(k+1)

private def terminalMoment (k : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ t in Ioi r, moment k f t

private def scaledMoment (k : ℕ) (f : ℝ → ℝ) (r : ℝ) : ℝ :=
  r^k * terminalMoment k f r

private theorem RadialEnergyData.momentInt {k : ℕ} {f : ℝ → ℝ} (hf : RadialEnergyData k f) :
    IntegrableOn (moment k f) (Ioi 0) := by
  obtain ⟨a, ha, C, _, htip⟩ := hf.tip
  obtain ⟨b, hb, D, htail⟩ := hf.tail
  refine integrableOn_ray (a := min a b) (b := b) (C := C) (D := D)
    (s := -(↑(k+2) : ℝ)) (lt_min ha hb) (min_le_right _ _) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    (hf.smooth.continuousOn.div (continuous_id.pow _).continuousOn
      (fun t ht => pow_ne_zero _ (show 0 < t from ht).ne')) ?_ ?_
  · intro t ht
    have ht' : 0 < t := ht.1
    rw [moment, norm_div, Real.norm_of_nonneg (pow_nonneg ht'.le _), div_le_iff₀ (pow_pos ht' _)]
    exact htip t ⟨ht', ht.2.trans_le (min_le_left _ _)⟩
  · intro t ht
    have ht' : 0 < t := hb.trans ht
    rw [moment, htail t ht, Real.rpow_neg ht'.le, Real.rpow_natCast, div_div,
      pow_succ' t (k+1), div_eq_mul_inv]

private theorem terminalMoment_bound {k : ℕ} {f : ℝ → ℝ}
    (hi : IntegrableOn (moment k f) (Ioi 0)) {t : ℝ} (ht : 0 ≤ t) :
    ‖terminalMoment k f t‖ ≤ ∫ r in Ioi (0 : ℝ), ‖moment k f r‖ :=
  (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_set hi.norm (Eventually.of_forall fun _ => norm_nonneg _)
      ((Ioi_subset_Ioi ht).eventuallyLE))

private theorem terminalMoment_tail {k : ℕ} {f : ℝ → ℝ} {b D : ℝ} (hb : 0 < b)
    (hf : ∀ t > b, f t = D/t) {r : ℝ} (hr : b < r) :
    terminalMoment k f r = (D/((k : ℝ)+1))/r^(k+1) := by
  have he : (∫ t in Ioi r, moment k f t) = ∫ t in Ioi r, D*(1/t^(k+2)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change moment k f t = D*(1/t^(k+2))
    rw [moment, hf t (hr.trans ht), div_div, pow_succ' t (k+1), div_eq_mul_inv, one_div]
  rw [terminalMoment, he, integral_const_mul, reciprocal_pow_integral k (hb.trans hr)]
  ring

private theorem terminalMoment_hasDerivAt {k : ℕ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hi : IntegrableOn (moment k f) (Ioi 0))
    {r : ℝ} (hr : 0 < r) : HasDerivAt (terminalMoment k f) (-moment k f r) r := by
  have hC : ContinuousOn (moment k f) (Ioi 0) :=
    hf.div (continuous_id.pow _).continuousOn
      (fun t ht => pow_ne_zero _ (show 0 < t from ht).ne')
  have hA : ContinuousAt (moment k f) r := hC.continuousAt (Ioi_mem_nhds hr)
  have hIp : IntervalIntegrable (moment k f) volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2
      (hi.mono_set Ioc_subset_Ioi_self)
  have hD := (intervalIntegral.integral_hasDerivAt_right hIp
    (hC.stronglyMeasurableAtFilter isOpen_Ioi r hr)
      hA)
  have h' := hD.const_sub (∫ t in Ioi (0 : ℝ), moment k f t)
  apply h'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hr] with t ht
  change (∫ x in Ioi t, moment k f x) = _
  have he := intervalIntegral.integral_interval_add_Ioi hi
    (hi.mono_set (Ioi_subset_Ioi (show 0 ≤ t from ht.le)))
  linarith

private theorem scaledMoment_hasDerivAt {k : ℕ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hi : IntegrableOn (moment k f) (Ioi 0))
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (scaledMoment k f) (((k : ℝ)*scaledMoment k f r-f r)/r) r := by
  have h := ((hasDerivAt_id' r).pow k).mul (terminalMoment_hasDerivAt hf hi hr)
  refine h.congr_deriv ?_
  dsimp only [scaledMoment, moment, id_eq]
  cases k with
  | zero => simp [neg_div]
  | succ k =>
    push_cast
    simp only [Pi.pow_apply, pow_succ r (k+1), pow_succ r k]
    field_simp [hr.ne']
    ring

private theorem scaledMoment_tail {k : ℕ} {f : ℝ → ℝ} {b D : ℝ} (hb : 0 < b)
    (hf : ∀ t > b, f t = D/t) {r : ℝ} (hr : b < r) :
    scaledMoment k f r = (D/((k : ℝ)+1))/r := by
  rw [scaledMoment, terminalMoment_tail hb hf hr, pow_succ]
  field_simp [(hb.trans hr).ne']

private theorem sq_div_integrable {f : ℝ → ℝ} {a b C D : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hcont : ContinuousOn f (Ioi 0))
    (hTip : ∀ t ∈ Ioo 0 a, ‖f t/t‖ ≤ C) (hTail : ∀ t > b, f t = D/t) :
    IntegrableOn (fun t => (f t/t)^2) (Ioi 0) := by
  refine integrableOn_ray (a := min a b) (b := b) (C := C^2) (D := D^2) (s := -4)
    (lt_min ha hb) (min_le_right _ _) (by norm_num)
    ((hcont.div continuous_id.continuousOn fun t ht => (show 0 < t from ht).ne').pow 2)
    ?_ ?_
  · intro t ht
    rw [norm_pow]
    have h := hTip t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    gcongr
  · intro t ht
    rw [hTail t ht, div_div, div_pow, div_eq_mul_inv, Real.rpow_neg (hb.trans ht).le,
      Real.rpow_ofNat]
    congr 2
    ring

private theorem RadialEnergyData.divSq {k : ℕ} {f : ℝ → ℝ} (hf : RadialEnergyData k f) :
    IntegrableOn (fun t => (f t/t)^2) (Ioi 0) := by
  obtain ⟨a, ha, C, hC, htip⟩ := hf.tip
  obtain ⟨b, hb, D, htail⟩ := hf.tail
  refine sq_div_integrable (a := min a 1) (C := C) (lt_min ha zero_lt_one) hb
    hf.smooth.continuousOn ?_ htail
  intro t ht
  have ht₀ : 0 < t := ht.1
  have ht₁ : t ≤ 1 := ht.2.le.trans (min_le_right _ _)
  rw [norm_div, Real.norm_of_nonneg ht₀.le, div_le_iff₀ ht₀]
  have h := htip t ⟨ht₀, ht.2.trans_le (min_le_left _ _)⟩
  rw [pow_succ] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left ht₀.le (pow_le_one₀ ht₀.le ht₁)) hC)

private theorem RadialEnergyData.densityInt {k : ℕ} {f : ℝ → ℝ} (hf : RadialEnergyData k f) :
    IntegrableOn (degreeDensity k f) (Ioi 0) :=
  hf.derivSq.add (hf.divSq.const_mul _)

private theorem lower_hasDerivAt {k : ℕ} (hk : 0 < k) {f : ℝ → ℝ}
    (hf : DifferentiableOn ℝ f (Ioi 0)) (hi : IntegrableOn (moment k f) (Ioi 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (lower k f) (deriv f t - 2*(k : ℝ)*(((k : ℝ)*scaledMoment k f t-f t)/t)) t := by
  have hF := (hf.differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hQ := scaledMoment_hasDerivAt hf.continuousOn hi ht
  apply (hF.sub (hQ.const_mul (2*(k : ℝ)))).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with r hr
  rw [lower_eq k hk f hr]
  unfold scaledMoment terminalMoment moment
  simp only [Pi.sub_apply]
  ring

private theorem scaledMoment_divSq {k : ℕ} (hk : 0 < k) {f : ℝ → ℝ}
    (hf : RadialEnergyData k f) : IntegrableOn (fun t => (scaledMoment k f t/t)^2) (Ioi 0) := by
  obtain ⟨b, hb, D, htail⟩ := hf.tail
  have hi := hf.momentInt
  refine sq_div_integrable (a := 1) (C := ∫ r in Ioi (0:ℝ), ‖moment k f r‖)
    zero_lt_one hb (fun t ht => ?_) (fun t ht => ?_) fun _ ht => scaledMoment_tail hb htail ht
  · exact (scaledMoment_hasDerivAt hf.smooth.continuousOn hi ht).continuousAt.continuousWithinAt
  · have ht₀ : 0 < t := ht.1
    have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have hEq : scaledMoment k f t/t = t^(k-1)*terminalMoment k f t := by
      rw [scaledMoment, ← hk', pow_succ, mul_assoc, mul_div_assoc, mul_comm t,
        mul_div_cancel_right₀ _ ht₀.ne', hk']
    rw [hEq, norm_mul, Real.norm_of_nonneg (pow_nonneg ht₀.le _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht₀.le ht.2.le)).trans
      (terminalMoment_bound hi ht₀.le)

private theorem derivativeSq_add {f g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hfC : ContinuousOn f s) (hgC : ContinuousOn g s)
    (hf : IntegrableOn (fun t => (f t)^2) s) (hg : IntegrableOn (fun t => (g t)^2) s) :
    IntegrableOn (fun t => (f t+g t)^2) s := by
  have hf' := (memLp_two_iff_integrable_sq (hfC.aestronglyMeasurable hs)).2 hf
  have hg' := (memLp_two_iff_integrable_sq (hgC.aestronglyMeasurable hs)).2 hg
  exact (memLp_two_iff_integrable_sq (hf'.add hg').aestronglyMeasurable).1 (hf'.add hg')

theorem RadialEnergyData.lower {k : ℕ} (hk : 0 < k) {f : ℝ → ℝ}
    (hf : RadialEnergyData k f) : RadialEnergyData (k-1) (lower k f) := by
  have hi := hf.momentInt
  have hF := hf.smooth.differentiableOn (by simp)
  have hC := hf.smooth.continuousOn
  have hV (t : ℝ) (ht : 0 < t) := lower_hasDerivAt hk hF hi ht
  have hQ (t : ℝ) (ht : 0 < t) := scaledMoment_hasDerivAt hC hi ht
  have hQc : ContinuousOn (scaledMoment k f) (Ioi 0) :=
    fun t ht => (hQ t ht).continuousAt.continuousWithinAt
  have hDc : ContinuousOn (deriv f) (Ioi 0) := hf.smooth.continuousOn_deriv_of_isOpen isOpen_Ioi (by simp)
  obtain ⟨a, ha, C, hC₀, htip⟩ := hf.tip
  obtain ⟨b, hb, D, htail⟩ := hf.tail
  let M := ∫ r in Ioi (0:ℝ), ‖moment k f r‖
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi (0 : ℝ))).2
    refine ⟨fun t ht => (hV t ht).differentiableAt.differentiableWithinAt, ?_⟩
    have hcV : ContinuousOn
        (fun t => deriv f t - 2*(k : ℝ)*(((k : ℝ)*scaledMoment k f t-f t)/t)) (Ioi 0) := by
      exact hDc.sub (continuousOn_const.mul
        ((continuousOn_const.mul hQc |>.sub hC).div continuous_id.continuousOn
          fun t ht => (show 0 < t from ht).ne'))
    refine hcV.congr ?_
    intro t ht
    exact (hV t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioi 0 t ht)
  · refine ⟨min a 1, lt_min ha zero_lt_one, C*a+2*(k : ℝ)*M, ?_, ?_⟩
    · positivity
    · intro t ht
      have ht₀ : 0 < t := ht.1
      have hta := ht.2.trans_le (min_le_left _ _)
      have hkm : k - 1 + 1 = k := Nat.sub_add_cancel hk
      rw [hkm, lower_eq k hk f ht₀]
      calc
        _ ≤ ‖f t‖ + ‖2*(k : ℝ)*t^k*terminalMoment k f t‖ := norm_sub_le _ _
        _ ≤ C*t^(k+1)+ 2*(k : ℝ)*t^k*M := by
          rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2*(k : ℝ)*t^k)]
          exact add_le_add (htip t ⟨ht₀, hta⟩)
            (mul_le_mul_of_nonneg_left (terminalMoment_bound hi ht₀.le) (by positivity))
        _ ≤ (C*a+2*(k : ℝ)*M)*t^k := by
          rw [pow_succ]
          nlinarith [mul_nonneg hC₀ (mul_nonneg (pow_nonneg ht₀.le k) (sub_nonneg.mpr hta.le))]
  · refine ⟨b, hb, D-2*(k : ℝ)*(D/((k : ℝ)+1)), fun t ht => ?_⟩
    have ht₀ := hb.trans ht
    change Cone.lower k f t = _
    rw [lower_eq k hk f ht₀, htail t ht, mul_assoc (2*(k : ℝ)),
      show t^k * (∫ r in Ioi t, f r/r^(k+1)) =
        (D/((k : ℝ)+1))/t from scaledMoment_tail hb htail ht]
    ring
  · have hQint := scaledMoment_divSq hk hf
    have hd := hf.divSq
    have h1 : IntegrableOn (fun t => ((k : ℝ)*(scaledMoment k f t/t))^2) (Ioi 0) := by
      simp_rw [mul_pow]
      exact hQint.const_mul _
    have h2 : IntegrableOn (fun t => (-(f t/t))^2) (Ioi 0) := by simpa only [neg_sq] using hd
    have hne (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : t ≠ 0 := (show 0 < t from ht).ne'
    have hc1 : ContinuousOn (fun t => (k : ℝ)*(scaledMoment k f t/t)) (Ioi 0) :=
      continuousOn_const.mul (hQc.div continuous_id.continuousOn hne)
    have hc2 : ContinuousOn (fun t => -(f t/t)) (Ioi 0) :=
      (hC.div continuous_id.continuousOn hne).neg
    have h3 := derivativeSq_add measurableSet_Ioi hc1 hc2 h1 h2
    have h4 : IntegrableOn
        (fun t => (-(2*(k : ℝ))*((k : ℝ)*(scaledMoment k f t/t)+ -(f t/t)))^2) (Ioi 0) := by
      simpa only [mul_pow, IntegrableOn] using h3.const_mul ((-(2*(k : ℝ)))^2)
    refine (derivativeSq_add measurableSet_Ioi hDc
      (continuousOn_const.mul (hc1.add hc2)) hf.derivSq h4).congr_fun ?_ measurableSet_Ioi
    intro t ht
    change (deriv f t + -(2*(k : ℝ))*((k : ℝ)*(scaledMoment k f t/t) + -(f t/t)))^2 =
      (deriv (Cone.lower k f) t)^2
    rw [(hV t ht).deriv]
    ring

private def energyBoundary (k : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  2*(k : ℝ)*t * ((((k : ℝ)*scaledMoment k f t-f t)/t)^2 +
    ((k : ℝ)*(scaledMoment k f t/t))^2)

private theorem energyBoundary_hasDerivAt {k : ℕ} (hk : 0 < k) {f : ℝ → ℝ}
    (hf : RadialEnergyData k f) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (energyBoundary k f)
      (degreeDensity (k-1) (lower k f) t - degreeDensity k f t) t := by
  have hi := hf.momentInt
  have hF := (hf.smooth.differentiableOn (by simp) |>.differentiableAt (Ioi_mem_nhds ht)).hasDerivAt
  have hQ := scaledMoment_hasDerivAt hf.smooth.continuousOn hi ht
  have hT := hasDerivAt_id' t
  have hA := ((hQ.const_mul (k : ℝ)).sub hF).div hT ht.ne'
  have hB := (hQ.div hT ht.ne').const_mul (k : ℝ)
  refine ((hT.const_mul (2*(k : ℝ))).mul ((hA.pow 2).add (hB.pow 2))).congr_deriv ?_
  have hkn : ((k-1 : ℕ) : ℝ) = (k : ℝ)-1 := by simpa using (Nat.cast_sub (R := ℝ) (show 1 ≤ k from hk))
  have hv := (lower_hasDerivAt hk (hf.smooth.differentiableOn (by simp)) hi ht).deriv
  have hv' : lower k f t = f t - 2*(k : ℝ)*scaledMoment k f t := by
    rw [lower_eq k hk f ht]
    unfold scaledMoment terminalMoment moment
    ring
  rw [degreeDensity, degreeDensity, hv, hv', hkn]
  simp only [Pi.sub_apply, Pi.div_apply, Pi.add_apply, Pi.pow_apply]
  dsimp
  field_simp [ht.ne']
  ring

private theorem energyBoundary_atTop {k : ℕ} {f : ℝ → ℝ} (hf : RadialEnergyData k f) :
    Tendsto (energyBoundary k f) atTop (𝓝 0) := by
  obtain ⟨b, hb, D, htail⟩ := hf.tail
  let E := D/((k : ℝ)+1)
  let C := 2*(k : ℝ)*(((k : ℝ)*E-D)^2+((k : ℝ)*E)^2)
  have h : Tendsto (fun t => C/t^3) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0))
  apply h.congr'
  filter_upwards [eventually_gt_atTop b] with t ht
  rw [energyBoundary, htail t ht, scaledMoment_tail hb htail ht]
  dsimp only [C, E]
  field_simp [(hb.trans ht).ne']

private theorem energyBoundary_atTip {k : ℕ} (hk : 0 < k) {f : ℝ → ℝ}
    (hf : RadialEnergyData k f) : ContinuousWithinAt (energyBoundary k f) (Ici 0) 0 := by
  obtain ⟨a, ha, C, hC, htip⟩ := hf.tip
  let M := ∫ r in Ioi (0 : ℝ), ‖moment k f r‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hzero : energyBoundary k f 0 = 0 := by simp [energyBoundary]
  rw [ContinuousWithinAt, hzero]
  have hpos : ∀ᶠ t : ℝ in 𝓝[Ici 0] 0, 0 ≤ t := self_mem_nhdsWithin
  have hsmall : ∀ᶠ t : ℝ in 𝓝[Ici 0] 0, t < min a 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min ha zero_lt_one))
  let K := 2*(k : ℝ)*(((k : ℝ)*M+C)^2+((k : ℝ)*M)^2)
  have hlim : Tendsto (fun t : ℝ => K*t) (𝓝[Ici 0] 0) (𝓝 0) := by
    have hId : Tendsto (fun t : ℝ => t) (𝓝[Ici 0] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [mul_zero] using hId.const_mul K
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hpos] with t ht
    exact mul_nonneg (mul_nonneg (by positivity) ht) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · filter_upwards [hpos, hsmall] with t ht hs
    rcases ht.eq_or_lt with rfl | ht
    · simp [hzero]
    have ht₁ : t ≤ 1 := hs.le.trans (min_le_right _ _)
    have hq : ‖scaledMoment k f t/t‖ ≤ M := by
      have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk
      have hEq : scaledMoment k f t/t = t^(k-1)*terminalMoment k f t := by
        rw [scaledMoment, ← hk', pow_succ, mul_assoc, mul_div_assoc, mul_comm t,
          mul_div_cancel_right₀ _ ht.ne', hk']
      rw [hEq, norm_mul, Real.norm_of_nonneg (pow_nonneg ht.le _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.le ht₁) |>.trans
        (terminalMoment_bound hf.momentInt ht.le)
    have hp : ‖f t/t‖ ≤ C := by
      rw [norm_div, Real.norm_of_nonneg ht.le, div_le_iff₀ ht]
      have h := htip t ⟨ht, hs.trans_le (min_le_left _ _)⟩
      rw [pow_succ] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left ht.le (pow_le_one₀ ht.le ht₁)) hC)
    have hq' : ‖(k : ℝ)*(scaledMoment k f t/t)‖ ≤ (k : ℝ)*M := by
      rw [norm_mul, Real.norm_natCast]
      exact mul_le_mul_of_nonneg_left hq (by positivity)
    have hA : ‖((k : ℝ)*scaledMoment k f t-f t)/t‖ ≤ (k : ℝ)*M+C := by
      rw [sub_div, mul_div_assoc]
      exact (norm_sub_le _ _).trans (add_le_add hq' hp)
    have hA' : (((k : ℝ)*scaledMoment k f t-f t)/t)^2 ≤ ((k : ℝ)*M+C)^2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      gcongr
    have hB' : ((k : ℝ)*(scaledMoment k f t/t))^2 ≤ ((k : ℝ)*M)^2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      gcongr
    calc
      _ ≤ 2*(k : ℝ)*t*(((k : ℝ)*M+C)^2+((k : ℝ)*M)^2) :=
        mul_le_mul_of_nonneg_left (add_le_add hA' hB') (by positivity)
      _ = K*t := by unfold K; ring

theorem lower_degreeEnergy {k : ℕ} (hk : 0 < k) {f : ℝ → ℝ} (hf : RadialEnergyData k f) :
    degreeEnergy (k-1) (lower k f) = degreeEnergy k f := by
  have hV := (hf.lower hk).densityInt
  have hF := hf.densityInt
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto (energyBoundary_atTip hk hf)
    (fun _ ht => energyBoundary_hasDerivAt hk hf ht) (hV.sub hF) (energyBoundary_atTop hf)
  rw [integral_sub hV hF, show energyBoundary k f 0 = 0 by simp [energyBoundary], sub_zero] at hFTC
  exact sub_eq_zero.mp hFTC

theorem lowerAll_degreeEnergy (k : ℕ) {f : ℝ → ℝ} (hf : RadialEnergyData k f) :
    degreeEnergy 0 (lowerAll k f) = degreeEnergy k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    change degreeEnergy 0 (lowerAll k (lower (k+1) f)) = _
    exact (ih (hf.lower (Nat.succ_pos k))).trans (lower_degreeEnergy (Nat.succ_pos k) hf)

open private tensorT_zero_below smoothList_mode_data smoothList_band_order
  from QG.Scalar.Measurements.Area.Focusing.FlatConePairing

/-- The first inverse removes the tensor primitive including its exterior tail. -/
theorem lower_one_tensorT {f : ℝ → ℝ} (hf : Continuous f) {b : ℝ}
    (hzero : ∀ t ≤ 0, f t = 0) (htail : ∀ t ≥ b, f t = 0) :
    lower 1 (tensorT f) = f := by
  funext t
  by_cases ht : 0 < t
  · rw [lower_eq 1 Nat.one_pos _ ht]
    norm_num only [Nat.cast_one, pow_one, mul_one]
    rw [tensorT_weighted_integral hf htail ht, tensorT]
    field_simp [ht.ne']
    ring
  · have hle := le_of_not_gt ht
    rw [lower_zero_of_nonpos 1 (fun r hr => tensorT_zero_below le_rfl hzero (r := r) hr) hle, hzero t hle]

/-- The whole transformed profile at each mode, with its prescribed tail. -/
theorem transformed_radialEnergyData {Y : Profile} {I : Band} (hY : smoothList Y I.range)
    (j : ModeIndex) : RadialEnergyData j.degree (transformShape Y j) := by
  let f := transformShape Y j
  have h := flatCone_transformed_mode_data hY j
  have hA := (smoothList_band_order I).1
  have hB : 0 < I.B := hA.trans (smoothList_band_order I).2
  obtain ⟨hh, _, hb⟩ := smoothList_mode_data hY j
  refine ⟨(h.1.of_le (by simp)).contDiffOn, ⟨I.A, hA, 0, le_rfl, ?_⟩, ?_, h.2.2.2.1⟩
  · intro t ht
    simp [h.2.1 t ht.2.le]
  · by_cases hj : j.type = .scalar
    · exact ⟨I.B, hB, 0, fun t ht => by simp [transformShape, hj, hb t ht.le]⟩
    · refine ⟨I.B, hB, -2*(∫ x in (0:ℝ)..I.B, Y j x), fun t ht => ?_⟩
      rw [transformShape, ite_eq_right hj, tensorT_exterior hh.continuous hb ht.le]
      ring

theorem transformed_lowerAll_energy {Y : Profile} {I : Band} (hY : smoothList Y I.range)
    (j : ModeIndex) :
    (∫ t in Ioi (0 : ℝ), (deriv (lowerAll j.degree (transformShape Y j)) t)^2) / 2 =
      flatCone_modeEnergy (transformShape Y) j := by
  have he := lowerAll_degreeEnergy j.degree (transformed_radialEnergyData hY j)
  have hzero (f : ℝ → ℝ) (t : ℝ) : degreeDensity 0 f t = (deriv f t)^2 := by
    simp [degreeDensity]
  unfold degreeEnergy at he
  simp_rw [hzero] at he
  rw [he, flatCone_modeEnergy]
  rfl

end QG.Scalar.Measurements.Area.Cone
