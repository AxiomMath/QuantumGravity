import QG.Canonical.Faces
import QG.Boson.LegActions
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Compact one-mode tests for the physical sourced area readout. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff ENNReal Convolution Classical Topology

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Null Canonical.AreaSource

variable {I : Band} {Y : Profile}

private theorem areaBump_smooth (A : Window I Y) (δ : ℝ) : ContDiff ℝ (∞ : ℕ∞ω) (A.bump δ) := by
  unfold Window.bump
  exact contDiff_const.mul (A.mollifierSmooth.comp (contDiff_id.div_const δ))

private theorem areaBump_even (A : Window I Y) (δ : ℝ) : Function.Even (A.bump δ) := by
  intro u
  rw [Window.bump, Window.bump, neg_div, A.symmetric]

private theorem areaBump_support (A : Window I Y) {δ : ℝ} (hδ : 0 < δ) :
    tsupport (A.bump δ) ⊆ Icc (-δ) δ := by
  refine closure_minimal (fun u hu => ?_) isClosed_Icc
  by_contra h
  have hScaled : u/δ ∉ Icc (-1 : ℝ) 1 := by
    rintro ⟨hl, hr⟩
    exact h ⟨by simpa only [neg_one_mul] using (le_div_iff₀ hδ).mp hl,
      by simpa only [one_mul] using (div_le_iff₀ hδ).mp hr⟩
  have hzero := image_eq_zero_of_notMem_tsupport (fun hh => hScaled (A.mollifierSupport hh))
  exact hu (by simp [Window.bump, hzero])

private theorem areaBump_compact (A : Window I Y) {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (A.bump δ) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (areaBump_support A hδ)

private theorem areaBump_mass (A : Window I Y) {δ : ℝ} (hδ : 0 < δ) :
    (∫ u, A.bump δ u) = 1 := by
  have h := Measure.integral_comp_smul_of_nonneg volume A.mollifier δ⁻¹
    (hR := inv_nonneg.mpr hδ.le)
  simp only [smul_eq_mul, Module.finrank_self, pow_one, inv_inv, A.mollifierMass, mul_one] at h
  simp only [Window.bump, integral_const_mul, div_eq_inv_mul, h,
    inv_mul_cancel₀ hδ.ne']

private theorem anchor_compact (A : Window I Y) : HasCompactSupport A.anchor :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (A.anchorSupport.trans Ioo_subset_Icc_self)

private theorem areaBump_integrable (A : Window I Y) {δ : ℝ} (hδ : 0 < δ) :
    Integrable (A.bump δ) :=
  (areaBump_smooth A δ).continuous.integrable_of_hasCompactSupport (areaBump_compact A hδ)

private theorem areaAnchor_integrable (A : Window I Y) : Integrable A.anchor :=
  A.anchorSmooth.continuous.integrable_of_hasCompactSupport (anchor_compact A)

private theorem areaAnchor_lower (A : Window I Y) :
    ∃ a ∈ Ioo I.A A.lo, ∀ x ∈ tsupport A.anchor, a ≤ x := by
  have hNonempty : (tsupport A.anchor).Nonempty := by
    by_contra h
    have hZero : A.anchor = 0 := by
      funext x
      exact image_eq_zero_of_notMem_tsupport (fun hx => h ⟨x, hx⟩)
    simpa [hZero] using A.anchorMass
  obtain ⟨a, ha, hmin⟩ := (anchor_compact A).exists_isMinOn hNonempty continuous_id.continuousOn
  exact ⟨a, A.anchorSupport ha, hmin⟩

private def leftIntegral (f : ℝ → ℝ) (u : ℝ) : ℝ := ∫ v in Iic u, f v

private theorem leftIntegral_hasDerivAt {f : ℝ → ℝ} (hf : Integrable f)
    (hc : Continuous f) (u : ℝ) : HasDerivAt (leftIntegral f) (f u) u := by
  have heq : leftIntegral f = fun v => leftIntegral f 0 + ∫ x in (0 : ℝ)..v, f x := by
    funext v
    rw [← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
    unfold leftIntegral
    ring
  rw [heq]
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add _

private theorem leftIntegral_smooth {f : ℝ → ℝ} (hf : Integrable f)
    (hc : ContDiff ℝ (∞ : ℕ∞ω) f) : ContDiff ℝ (∞ : ℕ∞ω) (leftIntegral f) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (leftIntegral_hasDerivAt hf hc.continuous t).differentiableAt, ?_⟩
  have he : deriv (leftIntegral f) = f := funext fun t => (leftIntegral_hasDerivAt hf hc.continuous t).deriv
  rwa [he]

private theorem leftIntegral_bump_shift (A : Window I Y) (δ t v : ℝ) :
    (∫ u in Iic v, A.bump δ (t-u)) = leftIntegral (A.bump δ) (v-t) := by
  let E := Homeomorph.addRight (-t)
  have he : E ⁻¹' Iic (v-t) = Iic v := by
    ext u
    change u + -t ≤ v-t ↔ u ≤ v
    rw [← sub_eq_add_neg, sub_le_sub_iff_right]
  have h := (measurePreserving_add_right (volume : Measure ℝ) (-t)).setIntegral_preimage_emb
    E.isClosedEmbedding.measurableEmbedding (A.bump δ) (Iic (v-t))
  change (∫ u in E ⁻¹' Iic (v-t), A.bump δ (u + -t)) = _ at h
  rw [he] at h
  unfold leftIntegral
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Iic
  intro u _
  change A.bump δ (t-u) = A.bump δ (u + -t)
  rw [← sub_eq_add_neg, ← neg_sub t u, areaBump_even]

private theorem primitive_eq_leftIntegral (A : Window I Y) {δ : ℝ} (hδ : 0 < δ) (t v : ℝ) :
    A.primitive δ t v = -(leftIntegral (A.bump δ) (v-t) - leftIntegral A.anchor v)/2 := by
  have ht : Integrable (fun u => A.bump δ (t-u)) := by
    have hc : Continuous (fun u => A.bump δ (t-u)) :=
      (areaBump_smooth A δ).continuous.comp (continuous_const.sub continuous_id)
    refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_Icc (a := t-δ) (b := t+δ)) ?_)
    intro u hu
    apply image_eq_zero_of_notMem_tsupport
    intro h
    obtain ⟨hl, hr⟩ := areaBump_support A hδ h
    exact hu ⟨by linarith, by linarith⟩
  rw [Window.primitive, integral_sub ht.integrableOn (areaAnchor_integrable A).integrableOn,
    leftIntegral_bump_shift]
  rfl

private theorem primitive_hasDerivAt_center (A : Window I Y) {δ : ℝ} (hδ : 0 < δ) (t v : ℝ) :
    HasDerivAt (fun r => A.primitive δ r v) (A.bump δ (t-v) / 2) t := by
  have hb := areaBump_integrable A hδ
  have hInner : HasDerivAt (fun r : ℝ => v-r) (-1) t := by
    simpa only [zero_sub] using (hasDerivAt_id' t).const_sub v
  have h := ((leftIntegral_hasDerivAt hb (areaBump_smooth A δ).continuous (v-t)).comp t hInner)
  simp_rw [primitive_eq_leftIntegral A hδ]
  convert ((h.sub_const (leftIntegral A.anchor v)).neg.div_const 2) using 1
  all_goals first | rfl | (rw [← neg_sub t v, areaBump_even]; ring)

private theorem primitive_hasDerivAt_radial (A : Window I Y) {δ : ℝ} (hδ : 0 < δ) (t v : ℝ) :
    HasDerivAt (A.primitive δ t) (-(A.bump δ (t-v) - A.anchor v)/2) v := by
  have hb := areaBump_integrable A hδ
  have ha := areaAnchor_integrable A
  have h := ((leftIntegral_hasDerivAt hb (areaBump_smooth A δ).continuous (v-t)).comp v
    ((hasDerivAt_id v).sub_const t)).sub (leftIntegral_hasDerivAt ha A.anchorSmooth.continuous v)
  change HasDerivAt (fun v => A.primitive δ t v) _ v
  simp_rw [primitive_eq_leftIntegral A hδ]
  convert h.neg.div_const 2 using 1
  all_goals first | rfl | rw [mul_one, ← neg_sub t v, areaBump_even]

/-- The active mode of the canonical probe is the center derivative of
the compact anchored primitive divided by the positive center. -/
theorem areaProbe_apply_mode (A : Window I Y) {δ t : ℝ} (hδ : 0 < δ) (ht : t ≠ 0)
    (j : ModeIndex) (v : ℝ) :
    A.probe δ t j j v = A.bump δ (t-v) / (2*t) - A.primitive δ t v / t^2 := by
  have h : deriv (fun r => A.primitive δ r v / r) t =
      (A.bump δ (t-v) / 2 * t - A.primitive δ t v * 1) / t^2 :=
    ((primitive_hasDerivAt_center A hδ t v).div (hasDerivAt_id' t) ht).deriv
  simp only [Window.probe, ite_true]
  rw [h]
  field_simp [ht]

private theorem areaProbe_mode_smooth (A : Window I Y) {δ t : ℝ} (hδ : 0 < δ) (ht : t ≠ 0)
    (j : ModeIndex) : ContDiff ℝ (∞ : ℕ∞ω) (A.probe δ t j j) := by
  have hb := areaBump_integrable A hδ
  have ha := areaAnchor_integrable A
  have hP : ContDiff ℝ (∞ : ℕ∞ω) (fun v => A.primitive δ t v) := by
    simp_rw [primitive_eq_leftIntegral A hδ t]
    exact (((leftIntegral_smooth hb (areaBump_smooth A δ)).comp (contDiff_id.sub contDiff_const)).sub
      (leftIntegral_smooth ha A.anchorSmooth)).neg.div_const 2
  change ContDiff ℝ (∞ : ℕ∞ω) (fun v => A.probe δ t j j v)
  simp_rw [areaProbe_apply_mode A hδ ht]
  exact (((areaBump_smooth A δ).comp (contDiff_const.sub contDiff_id)).div_const (2*t)).sub
    (hP.div_const (t^2))

private theorem areaProbe_mode_support (A : Window I Y) {δ t : ℝ} (hδ : 0 < δ) (ht : t ≠ 0)
    {a : ℝ} (ha : ∀ x ∈ tsupport A.anchor, a ≤ x) (j : ModeIndex) :
    tsupport (A.probe δ t j j) ⊆ Icc (min a (t-δ)) (max A.lo (t+δ)) := by
  refine closure_minimal (fun v hv => ?_) isClosed_Icc
  by_contra h
  have hb : A.bump δ (t-v) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    obtain ⟨hl, hr⟩ := areaBump_support A hδ hmem
    exact h ⟨(min_le_right _ _).trans (by linarith), (show v ≤ t+δ by linarith).trans (le_max_right _ _)⟩
  have hp : A.primitive δ t v = 0 := by
    rw [primitive_eq_leftIntegral A hδ]
    by_cases hl : v < min a (t-δ)
    · have hB : leftIntegral (A.bump δ) (v-t) = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro u hu
        exact image_eq_zero_of_notMem_tsupport (fun hu' => by
          have := (areaBump_support A hδ hu').1
          have hv' := hl.trans_le (min_le_right a (t-δ))
          change u ≤ v-t at hu
          linarith)
      have hA : leftIntegral A.anchor v = 0 := by
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro u hu
        exact image_eq_zero_of_notMem_tsupport (fun hu' =>
          (not_lt_of_ge (ha u hu')) ((show u ≤ v from hu).trans_lt (hl.trans_le (min_le_left _ _))))
      simp [hB, hA]
    · have hr : max A.lo (t+δ) < v := lt_of_not_ge (fun hr => h ⟨le_of_not_gt hl, hr⟩)
      have hB : leftIntegral (A.bump δ) (v-t) = 1 := by
        rw [leftIntegral, ← areaBump_mass A hδ]
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro u hu
        exact image_eq_zero_of_notMem_tsupport (fun hu' => hu ((areaBump_support A hδ hu').2.trans
          (show δ ≤ v-t by linarith [le_max_right A.lo (t+δ)])))
      have hA : leftIntegral A.anchor v = 1 := by
        rw [leftIntegral, ← A.anchorMass]
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro u hu
        exact image_eq_zero_of_notMem_tsupport (fun hu' => hu
          ((A.anchorSupport hu').2.le.trans ((le_max_left A.lo (t+δ)).trans hr.le)))
      simp [hB, hA]
  exact hv (by simp [areaProbe_apply_mode A hδ ht j v, hb, hp])

private theorem areaProbe_off_mode (A : Window I Y) (δ t : ℝ) {j k : ModeIndex} (h : k ≠ j) :
    A.probe δ t j k = 0 := by
  funext v
  simp [Window.probe, h]

private theorem compact_derivatives {g : ℝ → ℝ} (hg : HasCompactSupport g) (n : ℕ) :
    HasCompactSupport (iteratedDeriv n g) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero]
  | succ n ih =>
      rw [iteratedDeriv_succ]
      exact ih.of_isClosed_subset isClosed_closure tsupport_deriv_subset

/-- Both cutoff collars keep the entire one-mode probe inside the actual
band. Every weighted angular derivative sum reduces to its one active term. -/
theorem areaProbe_smoothList (A : Window I Y) {δ t : ℝ} (hδ : 0 < δ)
    (hLeft : δ < A.lo-I.A) (hRight : δ < I.B-A.hi) (ht : t ∈ Icc A.lo A.hi) (j : ModeIndex) :
    smoothList (A.probe δ t j) I.range := by
  obtain ⟨a, haI, ha⟩ := areaAnchor_lower A
  have ht0 : 0 < t := (sub_pos.mpr I.inside.2).trans (A.inside.1.trans_le ht.1)
  let K := Icc (min a (t-δ)) (max A.lo (t+δ))
  have hK : IsCompact K := isCompact_Icc
  have hKI : K ⊆ I.range := by
    intro u hu
    exact ⟨(lt_min haI.1 (by linarith [ht.1])).trans_le hu.1,
      hu.2.trans_lt (max_lt (A.inside.2.1.trans A.inside.2.2) (by linarith [ht.2]))⟩
  have hs := areaProbe_mode_support A hδ ht0.ne' ha j
  have hS := areaProbe_mode_smooth A hδ ht0.ne' j
  have hc : HasCompactSupport (A.probe δ t j j) := hK.of_isClosed_subset isClosed_closure hs
  refine ⟨⟨K, hK, hKI, ?_⟩, ?_, ?_⟩
  · intro k
    by_cases hk : k = j
    · simpa only [hk] using hs
    · simp [areaProbe_off_mode A δ t hk]
  · intro k n
    by_cases hk : k = j
    · rw [hk]
      exact hS.of_le (by simp)
    · rw [areaProbe_off_mode A δ t hk]
      exact contDiff_const
  · intro n m
    rw [tsum_eq_single j]
    · have hi : Integrable (fun v => (iteratedDeriv n (A.probe δ t j j) v)^2) := by
        apply ((hS.continuous_iteratedDeriv n (by simp)).pow 2).integrable_of_hasCompactSupport
        simpa only [pow_two] using (compact_derivatives hc n).mul_right
          (f' := iteratedDeriv n (A.probe δ t j j))
      have hm := hi.const_mul (((j.degree:ℝ)+1)^m)
      exact (ofReal_integral_eq_lintegral_ofReal hm
        (Eventually.of_forall fun _ => by positivity)).symm.trans_lt ENNReal.ofReal_lt_top
    · intro k hk
      simp [areaProbe_off_mode A δ t hk]

private theorem areaProbe_mode_deriv (A : Window I Y) {δ t : ℝ} (hδ : 0 < δ) (ht : t ≠ 0)
    (j : ModeIndex) (v : ℝ) :
    deriv (A.probe δ t j j) v =
      -deriv (A.bump δ) (t-v) / (2*t) + (A.bump δ (t-v) - A.anchor v) / (2*t^2) := by
  have hb := ((areaBump_smooth A δ).differentiable (by simp) (t-v)).hasDerivAt
  have hInner : HasDerivAt (fun u : ℝ => t-u) (-1) v := by
    simpa only [zero_sub] using (hasDerivAt_id' v).const_sub t
  have h : deriv (fun u => A.bump δ (t-u) / (2*t) - A.primitive δ t u / t^2) v =
      deriv (A.bump δ) (t-v) * -1 / (2*t) - (-(A.bump δ (t-v)-A.anchor v)/2) / t^2 :=
    (((hb.comp v hInner).div_const (2*t)).sub
      ((primitive_hasDerivAt_radial A hδ t v).div_const (t^2))).deriv
  have he : A.probe δ t j j = fun u =>
      A.bump δ (t-u) / (2*t) - A.primitive δ t u / t^2 :=
    funext (areaProbe_apply_mode A hδ ht j)
  rw [he, h]
  ring

private theorem areaConvolution_hasDerivAt (A : Window I Y) {δ : ℝ} (hδ : 0 < δ)
    (hY : Continuous (Y j)) (t : ℝ) :
    HasDerivAt (fun r => ∫ u, A.bump δ (r-u) * Y j u)
      (∫ u, deriv (A.bump δ) (t-u) * Y j u) t := by
  have h := (areaBump_compact A hδ).hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (hY.locallyIntegrable (μ := volume)) ((areaBump_smooth A δ).of_le (by simp)) t
  have he : (Y j ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] A.bump δ) =
      fun r => ∫ u, A.bump δ (r-u) * Y j u := by
    funext r
    simp only [convolution_def, ContinuousLinearMap.mul_apply', mul_comm]
  rw [he, convolution_def] at h
  simpa only [ContinuousLinearMap.mul_apply', mul_comm] using h

/-- The radial form of the active probe is the exact derivative of the
mollified signal divided by the radius. The anchor contributes zero where
the signal is supported. -/
theorem areaProbe_radial_pairing (A : Window I Y) {δ t : ℝ} (hδ : 0 < δ)
    (ht : t ≠ 0) (hY : smoothList Y I.range) (j : ModeIndex) :
    -2 * (∫ v, Y j v * deriv (A.probe δ t j j) v) = A.slope δ j t := by
  have hYC : Continuous (Y j) := (hY.2.1 j 0).continuous
  have hYK : HasCompactSupport (Y j) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (A.signal j)
  have hAnchor (v : ℝ) : Y j v * A.anchor v = 0 := by
    by_cases hv : v < A.lo
    · have hz : Y j v = 0 := image_eq_zero_of_notMem_tsupport (fun hin => by
        have := (A.signal j hin).1
        linarith [A.marginPositive])
      simp [hz]
    · have hz : A.anchor v = 0 := image_eq_zero_of_notMem_tsupport (fun hin => hv (A.anchorSupport hin).2)
      simp [hz]
  have hInt : Integrable (fun v => A.bump δ (t-v) * Y j v) := by
    have hC : Continuous (fun v => A.bump δ (t-v) * Y j v) :=
      ((areaBump_smooth A δ).continuous.comp (continuous_const.sub continuous_id)).mul hYC
    exact hC.integrable_of_hasCompactSupport (hYK.mul_left (f := fun v => A.bump δ (t-v)))
  have hInt' : Integrable (fun v => deriv (A.bump δ) (t-v) * Y j v) :=
    (((areaBump_smooth A δ).continuous_deriv (by simp)).comp
      (continuous_const.sub continuous_id) |>.mul hYC).integrable_of_hasCompactSupport
        (hYK.mul_left (f := fun v => deriv (A.bump δ) (t-v)))
  have hs : A.slope δ j t =
      ((∫ v, deriv (A.bump δ) (t-v) * Y j v) * t -
        (∫ v, A.bump δ (t-v) * Y j v) * 1) / t^2 :=
    ((areaConvolution_hasDerivAt A hδ hYC t).div (hasDerivAt_id' t) ht).deriv
  calc
    _ = ∫ v, -2 * (Y j v * deriv (A.probe δ t j j) v) := (integral_const_mul _ _).symm
    _ = ∫ v, deriv (A.bump δ) (t-v) * Y j v / t - A.bump δ (t-v) * Y j v / t^2 := by
      apply integral_congr_ae
      refine ae_of_all _ fun v => ?_
      change -2 * (Y j v * deriv (A.probe δ t j j) v) =
        deriv (A.bump δ) (t-v) * Y j v / t - A.bump δ (t-v) * Y j v / t^2
      rw [areaProbe_mode_deriv A hδ ht]
      have hv := hAnchor v
      field_simp [ht]
      linear_combination hv
    _ = (∫ v, deriv (A.bump δ) (t-v) * Y j v) / t -
        (∫ v, A.bump δ (t-v) * Y j v) / t^2 := by
      have hSub : (∫ v, deriv (A.bump δ) (t-v) * Y j v / t - A.bump δ (t-v) * Y j v / t^2) =
          (∫ v, deriv (A.bump δ) (t-v) * Y j v / t) -
          (∫ v, A.bump δ (t-v) * Y j v / t^2) :=
        integral_sub (hInt'.div_const _) (hInt.div_const _)
      rw [hSub, integral_div, integral_div]
    _ = _ := by rw [hs]; field_simp [ht]

/-- On the actual band the canonical real symplectic form against the
one-mode probe reads the resolved slope. -/
theorem areaProbe_faceSigma (A : Window I Y) {δ t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ Icc A.lo A.hi) (hY : smoothList Y I.range) (j : ModeIndex) :
    faceSigma I.B Y (A.probe δ t j) = A.slope δ j t := by
  have hA : 0 < I.A := sub_pos.mpr I.inside.2
  have ht0 : 0 < t := hA.trans (A.inside.1.trans_le ht.1)
  have hB : 0 < I.B := ht0.trans (ht.2.trans_lt A.inside.2.2)
  let P := A.probe δ t j j
  have hPC := areaProbe_mode_smooth A hδ ht0.ne' j
  have hYC := hY.2.1 j 1
  have hP' : Continuous (deriv P) := hPC.continuous_deriv (by simp)
  have hY' : Continuous (deriv (Y j)) := hYC.continuous_deriv (by simp)
  have hZero {v : ℝ} (hv : v ∉ Ioo 0 I.B) : Y j v = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    obtain ⟨hl, hr⟩ := A.signal j h
    exact hv ⟨(hA.trans A.inside.1).trans_le (by linarith [A.marginPositive]),
      (show v ≤ A.hi by linarith [A.marginPositive]).trans_lt A.inside.2.2⟩
  have h0 : Y j 0 = 0 := hZero fun h => lt_irrefl _ h.1
  have hR : Y j I.B = 0 := hZero fun h => lt_irrefl _ h.2
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := Y j) (v := P) (a := 0) (b := I.B)
    (fun v _ => (hYC.differentiable (by simp) v).hasDerivAt)
    (fun v _ => (hPC.differentiable (by simp) v).hasDerivAt)
    (hY'.intervalIntegrable 0 I.B) (hP'.intervalIntegrable 0 I.B)
  have hIBP' : (∫ v in (0 : ℝ)..I.B, deriv (Y j) v * P v) =
      -(∫ v in (0 : ℝ)..I.B, Y j v * deriv P v) := by
    rw [h0, hR, zero_mul, zero_mul, sub_self, zero_sub] at hIBP
    linarith
  have hRegion : (∫ v in (0 : ℝ)..I.B, Y j v * deriv P v) = ∫ v, Y j v * deriv P v := by
    rw [intervalIntegral.integral_of_le hB.le]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv =>
      by simp [hZero (fun hv' => hv (Ioo_subset_Ioc_self hv'))]
  have hSub : (∫ v in (0 : ℝ)..I.B, Y j v * deriv P v - deriv (Y j) v * P v) =
      (∫ v in (0 : ℝ)..I.B, Y j v * deriv P v) - (∫ v in (0 : ℝ)..I.B, deriv (Y j) v * P v) :=
    intervalIntegral.integral_sub ((hYC.continuous.mul hP').intervalIntegrable 0 I.B)
      ((hY'.mul hPC.continuous).intervalIntegrable 0 I.B)
  unfold faceSigma
  rw [tsum_eq_single j]
  · change -(∫ v in (0 : ℝ)..I.B, Y j v * deriv P v - deriv (Y j) v * P v) = _
    rw [hSub, hIBP', hRegion,
      ← areaProbe_radial_pairing A hδ ht0.ne' hY j]
    ring
  · intro k hk
    simp [areaProbe_off_mode A δ t hk]

open Canonical.Null in
/-- The normalized flat inverse fixes the physical pairing on the two
transformed profiles. In particular the tensor entries keep the canonical
Volterra transformation on both arguments. -/
theorem areaProbe_flatInverse_pairing {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {H : Harmonics} (B : FlatInverse e H I) (A : Window I Y) (hY : smoothList Y I.range)
    {δ t : ℝ} (hδ : 0 < δ) (hLeft : δ < A.lo-I.A) (hRight : δ < I.B-A.hi)
    (ht : t ∈ Icc A.lo A.hi) (j : ModeIndex) :
    2*c.hbar*(pairAmp (B.test Y) (B.test (A.probe δ t j))).im =
      2*(shearGram (transformShape Y) (transformShape (A.probe δ t j))).im := by
  rw [Canonical.Null.FlatInverse.test, Canonical.Null.FlatInverse.test,
    B.norm Y _ hY (areaProbe_smoothList A hδ hLeft hRight ht j),
    Complex.div_ofReal_im]
  field_simp [c.quantum.ne']

/-- The canonical probe is an admissible physical amplitude after positive dilation. -/
theorem areaProbe_flatInverse_amplitude {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {H : Harmonics} (B : Canonical.Null.FlatInverse e H I) (A : Window I Y)
    {L δ t : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hLeft : δ < A.lo-I.A)
    (hRight : δ < I.B-A.hi) (ht : t ∈ Icc A.lo A.hi) (j : ModeIndex) :
    Amplitude (dilate L (B.test (A.probe δ t j))) :=
  Boson.dilate_valid hL (B.finite _ (areaProbe_smoothList A hδ hLeft hRight ht j)).1

/-- A cone identity relating the transformed Fourier pairing to the real
form on profiles supplies the final geometric step in the spectral shift. -/
theorem areaProbe_flatInverse_slope {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {H : Harmonics} (B : Canonical.Null.FlatInverse e H I) (A : Window I Y)
    (hY : smoothList Y I.range) {δ t : ℝ} (hδ : 0 < δ)
    (hLeft : δ < A.lo-I.A) (hRight : δ < I.B-A.hi) (ht : t ∈ Icc A.lo A.hi) (j : ModeIndex)
    (hCone : 2*(shearGram (transformShape Y) (transformShape (A.probe δ t j))).im =
      faceSigma I.B Y (A.probe δ t j)) :
    2*c.hbar*(pairAmp (B.test Y) (B.test (A.probe δ t j))).im = A.slope δ j t := by
  rw [areaProbe_flatInverse_pairing B A hY hδ hLeft hRight ht j, hCone,
    areaProbe_faceSigma A hδ ht hY j]

end QG.Scalar.Laboratory
