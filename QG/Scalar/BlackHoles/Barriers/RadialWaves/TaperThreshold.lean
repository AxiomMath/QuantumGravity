import QG.Scalar.BlackHoles.Barriers.RadialWaves.ThresholdPositive
import QG.Scalar.BlackHoles.Barriers.RadialWaves.StaticProfileFree
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Threshold transmission for the actual spatial taper. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Barriers

private theorem taperedV_zero_at_freeEnd (d : Taper) (i : Multiplet) {x : ℝ}
    (hx : tortoise (3*d.D/4) ≤ x) : taperedV d.ζ i x = 0 := by
  have hr : 2 < 3*d.D/4 := by linarith only [d.limits.1]
  have h := strictMono_radius.monotone hx
  rw [radius_tortoise hr] at h
  simp [taperedV,d.fade.2.2.2 _ h]

private theorem taperedV_nonneg (d : Taper) {i : Multiplet} (hi : i ∈ d.list) (x : ℝ) :
    0 ≤ taperedV d.ζ i x := by
  let r := radius x
  let R := max r (3*d.D/4)
  have hr : 0 < r := (by norm_num : (0 : ℝ) < 2).trans (radius_gt x)
  have h : 1-2/r ≤ 1-2/R :=
    sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) hr (le_max_left _ _)) _
  have hfade := d.fade.2.1 h
  rw [d.fade.2.2.2 R (le_max_right _ _)] at hfade
  exact mul_nonneg hfade (radialV_radius_pos i.1 i.2 (d.valid i hi) x).le

private theorem thresholdLeftEnvelope_integrable :
    IntegrableOn (fun x : ℝ => Real.exp (x/2) * (1+|x|)^2) (Iio 0) := by
  have hmon (n : ℕ) : IntegrableOn (fun x : ℝ => x^n * Real.exp (-(1/2:ℝ)*x)) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n) (b := 1/2)
      (by linarith only [Nat.cast_nonneg (α := ℝ) n]) one_pos (by norm_num)
    simpa only [Real.rpow_natCast,Real.rpow_one] using h
  have hpoly : IntegrableOn (fun x : ℝ => Real.exp (-(1/2:ℝ)*x) * (1+x)^2) (Ioi 0) := by
    refine (((hmon 0).add ((hmon 1).const_mul 2)).add (hmon 2)).congr_fun (fun x _ => ?_)
      measurableSet_Ioi
    simp only [Pi.add_apply]
    ring
  have h :=
    ((MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg volume)
      (Homeomorph.neg ℝ).measurableEmbedding).2 hpoly)
  change IntegrableOn (fun x : ℝ => Real.exp (-(1/2:ℝ)*(-x)) * (1+(-x))^2)
    ((fun x : ℝ => -x) ⁻¹' Ioi 0) at h
  have hes : ((fun x : ℝ => -x) ⁻¹' Ioi 0) = Iio 0 := by ext x; simp
  rw [hes] at h
  refine h.congr_fun (fun x hx => ?_) measurableSet_Iio
  change x < 0 at hx
  rw [abs_of_neg hx]
  ring

/-- Every allowed tapered potential has the quadratic Lebesgue moment
needed by the regular threshold Volterra kernel. -/
theorem taper_thresholdEnvelope_integrable (d : Taper) {i : Multiplet} (hi : i ∈ d.list) :
    Integrable (thresholdEnvelope (taperedV d.ζ i)) := by
  let f := thresholdEnvelope (taperedV d.ζ i)
  let U := max 0 (tortoise (3*d.D/4))
  have hf : Continuous f := by
    have hV := taperedV_continuous d i (d.valid i hi)
    unfold f thresholdEnvelope
    fun_prop
  obtain ⟨C,hC,hV,_⟩ := exists_radialV_tail_bounds i.1 i.2 (d.valid i hi)
  have hleft : IntegrableOn f (Iio 0) := by
    refine (thresholdLeftEnvelope_integrable.const_mul (2*C*Real.exp (-1))).mono'
      hf.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Iio (a := (0:ℝ)))] with x _
    rw [Real.norm_of_nonneg (by unfold f thresholdEnvelope; positivity)]
    calc
      f x ≤ (2*C*Real.exp (x/2-1))*(1+|x|)^2 := by
        unfold f thresholdEnvelope
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact (taperedV_abs_le d i x).trans (by
          simpa only [untaperedV,abs_of_pos (radialV_radius_pos i.1 i.2 (d.valid i hi) x)]
            using hV x)
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
  have hmiddle : IntegrableOn f (Icc 0 U) := hf.continuousOn.integrableOn_compact isCompact_Icc
  have hright : IntegrableOn f (Ioi U) := by
    refine (integrableOn_zero (s := Ioi U) (μ := volume)).congr_fun (fun x hx => ?_) measurableSet_Ioi
    have h := taperedV_zero_at_freeEnd d i ((le_max_right 0 _).trans (le_of_lt hx))
    simp [f,thresholdEnvelope,h]
  have hunion : Iio (0:ℝ) ∪ Icc 0 U ∪ Ioi U = univ := by
    ext x
    simp only [mem_union,mem_Iio,mem_Icc,mem_Ioi,mem_univ,iff_true]
    exact (lt_or_ge x 0).elim (fun h => Or.inl (.inl h)) fun h =>
      (le_or_gt x U).elim (fun hU => Or.inl (.inr ⟨h,hU⟩)) Or.inr
  rw [← integrableOn_univ, ← hunion]
  exact (hleft.union hmiddle).union hright

/-- On the whole small positive-frequency range, the regular transfer
recovers the certified tapered incoming Jost wave. -/
theorem taper_thresholdWave_eq (d : Taper) {i : Multiplet} (hi : i ∈ d.list)
    {k : ℝ} (hk : 0 < k) (hk₁ : k ≤ 1) (x : ℝ) :
    sameData (d.χ i k) (thresholdWave (taperedV d.ζ i) k) x := by
  let V := taperedV d.ζ i
  have hV := taperedV_continuous d i (d.valid i hi)
  have hM := taper_thresholdEnvelope_integrable d hi
  have hsmall : |k| ≤ 1 := by simpa only [abs_of_pos hk] using hk₁
  obtain ⟨hd,he,hin,_,_⟩ := d.jost i hi k hk
  have hde (y : ℝ) : -iteratedDeriv 2 (d.χ i k) y + (V y : ℂ)*d.χ i k y =
      (k : ℂ)^2*d.χ i k y := by
    simpa only [V,taperedV,untaperedV,tortoise_radius,Complex.ofReal_mul]
      using he (radius y) (radius_gt y)
  have hχ (y : ℝ) : d.χ i k y ≠ 0 := by
    intro hz
    have hc := current_eq hd hde hin y
    rw [hz,map_zero,zero_mul,Complex.zero_im] at hc
    exact hk.ne hc
  exact incoming_data
    (fun y _ => ⟨hd.differentiable (by decide) y,hasDerivAt_jost_deriv hd hde y⟩)
    (fun y _ => ⟨(thresholdWave_hasDerivAt hV hM hsmall y).differentiableAt,
      hasDerivAt_jost_deriv (thresholdWave_contDiff hV hM hsmall)
        (thresholdWave_eq hV hM hsmall) y⟩)
    (fun y _ => hχ y) hin (thresholdWave_asymptote hV hM hsmall hk)

/-- The zero-frequency slope of the actual repulsive taper is positive
at the free exit. -/
theorem taper_thresholdVelocity_pos (d : Taper) {i : Multiplet} (hi : i ∈ d.list) :
    0 < (thresholdVelocity (taperedV d.ζ i) 0 (tortoise (3*d.D/4))).re := by
  have hpos : 0 < taperedV d.ζ i (tortoise 3) := by
    have h3 : (3:ℝ) ∈ Ioc 0 (d.D/2) := ⟨by norm_num,by linarith only [d.limits.1]⟩
    rw [taperedV,untaperedV,radius_tortoise (by norm_num : (2:ℝ) < 3),
      d.fade.2.2.1 3 h3,one_mul]
    exact radialV_pos _ _ (d.valid i hi) (by norm_num)
  exact thresholdVelocity_zero_re_pos (taperedV_continuous d i (d.valid i hi))
    (taper_thresholdEnvelope_integrable d hi) (taperedV_nonneg d hi)
    (fun _ hx => taperedV_zero_at_freeEnd d i hx.le) hpos

/-- The transmission amplitude of each fixed taper and retained channel
vanishes at least linearly at threshold. -/
theorem taper_transmission_threshold (d : Taper) {i : Multiplet} (hi : i ∈ d.list) :
    ∃ C > (0:ℝ), ∃ ε ∈ Ioc (0:ℝ) 1, ∀ k ∈ Ioc 0 ε, ‖(d.A i k)⁻¹‖ ≤ C*k := by
  let V := taperedV d.ζ i
  let x := tortoise (3*d.D/4)
  let F (k : ℝ) := thresholdVelocity V k x + Complex.I*(k:ℂ)*thresholdWave V k x
  have hdata := thresholdWave_data_continuousAt_zero (taperedV_continuous d i (d.valid i hi))
    (taper_thresholdEnvelope_integrable d hi) x
  have h₁ : ContinuousAt (fun k => thresholdWave V k x) 0 := continuous_fst.continuousAt.comp hdata
  have h₂ : ContinuousAt (fun k => thresholdVelocity V k x) 0 := continuous_snd.continuousAt.comp hdata
  have hlinear : Continuous fun k : ℝ => Complex.I*(k:ℂ) := by fun_prop
  have hF : ContinuousAt F 0 := h₂.add (hlinear.continuousAt.mul h₁)
  have hF₀ : 0 < ‖F 0‖ := norm_pos_iff.mpr (by
    intro he
    have hp := taper_thresholdVelocity_pos d hi
    have hz := congrArg Complex.re he
    simp only [F,Complex.ofReal_zero,mul_zero,zero_mul,add_zero,Complex.zero_re] at hz
    exact hp.ne' hz)
  let a := ‖F 0‖/2
  have ha : 0 < a := half_pos hF₀
  have hN : {k | a < ‖F k‖} ∈ 𝓝 (0:ℝ) :=
    (hF.norm.tendsto.eventually (lt_mem_nhds (half_lt_self hF₀)))
  obtain ⟨δ,hδ,hδN⟩ := Metric.mem_nhds_iff.mp hN
  let ε := min (δ/2) 1
  refine ⟨2/a,by positivity,ε,⟨lt_min (half_pos hδ) one_pos,min_le_right _ _⟩,?_⟩
  intro k hk
  have hk₁ := hk.2.trans (min_le_right _ _)
  have hkball : k ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hk.1]
    exact ((hk.2).trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
  have hFbound : a ≤ ‖F k‖ := (hδN hkball).le
  have he := taper_thresholdWave_eq d hi hk.1 hk₁ x
  have hf := taper_wave_plane d hi hk.1 (le_rfl (a := 3*d.D/4))
  have hv : thresholdVelocity V k x = deriv (thresholdWave V k) x :=
    (thresholdWave_hasDerivAt (taperedV_continuous d i (d.valid i hi))
      (taper_thresholdEnvelope_integrable d hi) (by rwa [abs_of_pos hk.1]) x).deriv.symm
  have hformula : F k = 2*Complex.I*(k:ℂ)*(d.A i k)*cis (k*x) := by
    dsimp only [F]
    rw [hv,← he.1,← he.2,hf.1,hf.2,(planeField_deriv k x (d.A i k) (d.B i k)).deriv]
    unfold planeVelocity planeField
    ring
  have hn : ‖F k‖ = 2*k*‖d.A i k‖ := by
    rw [hformula]
    simp only [norm_mul,Complex.norm_two,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_of_nonneg hk.1.le,norm_cis]
  rw [hn] at hFbound
  rw [norm_inv]
  have hA : 0 < ‖d.A i k‖ := zero_lt_one.trans_le (taper_A_lower d hi hk.1)
  apply (inv_le_iff_one_le_mul₀ hA).mpr
  have hratio : 1 ≤ (2*k*‖d.A i k‖)/a := (le_div_iff₀ ha).mpr (by simpa only [one_mul] using hFbound)
  convert hratio using 1
  ring

end QG.Scalar.Barriers
