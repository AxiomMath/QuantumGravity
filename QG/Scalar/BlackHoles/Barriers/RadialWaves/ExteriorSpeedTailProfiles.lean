import QG.Scalar.BlackHoles.Barriers.RadialWaves.ExteriorSpeed
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Inverse-radius decay for the stationary mass and lapse profiles. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.Null (Block2)
open scoped Topology ContDiff

namespace QG.Scalar.Barriers

variable {d : Taper} (S : Static d)

private def massIntegrand (x : ℝ) : ℝ := 4*Real.pi*x^2*(S.S x).1 0 0

private def lapseNumerator (x : ℝ) : ℝ :=
  4*Real.pi*x*((S.S x).1 1 1 - (S.S x).1 0 0) - statRate d*x*deriv S.b x

open scoped Matrix.Norms.Frobenius in
private theorem stressEntry_smooth (i j : Idx) :
    ContDiffOn ℝ ∞ (fun x => (S.S x).1 i j) (Ioi d.collar) := by
  have hS : ContDiffOn ℝ ∞ S.S (Ioi d.collar) := contDiffOn_infty.mpr S.stationary.1
  let e : Block2 ≃L[ℝ] (Idx → Idx → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  intro x hx
  have h := e.contDiff.contDiffAt.comp_contDiffWithinAt x (hS.fst x hx)
  exact contDiffWithinAt_pi.mp (contDiffWithinAt_pi.mp h i) j

private def lapseIntegrand (x : ℝ) : ℝ := lapseNumerator S x/(1-2/x)

private theorem shift_deriv_right {x : ℝ} (hx : 5 < x) : deriv S.b x = 0 := by
  refine ((hasDerivAt_const x (-1:ℝ)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact static_shift_right S hy.le

private theorem massIntegrand_continuous : ContinuousOn (massIntegrand S) (Ici 6) :=
  ((continuousOn_const.mul (continuousOn_id.pow 2)).mul
    ((stressEntry_smooth S 0 0).continuousOn.mono (fun _ hx =>
      (by linarith only [d.limits.2.2] : d.collar < 6).trans_le hx)))

private theorem lapseIntegrand_continuous : ContinuousOn (lapseIntegrand S) (Ici 6) := by
  have h (i j : Idx) : ContinuousOn (fun x => (S.S x).1 i j) (Ici 6) :=
    (stressEntry_smooth S i j).continuousOn.mono (fun _ hx =>
      (by linarith only [d.limits.2.2] : d.collar < 6).trans_le hx)
  have hb : ContinuousOn (deriv S.b) (Ici 6) :=
    ((static_shift_smooth S).deriv' (n := ∞)).continuous.continuousOn
  have hx (x : ℝ) (hmem : x ∈ Ici (6:ℝ)) : 0 < x :=
    (by norm_num : (0:ℝ) < 6).trans_le hmem
  apply ((continuousOn_const.mul continuousOn_id |>.mul ((h 1 1).sub (h 0 0))).sub
    ((continuousOn_const.mul continuousOn_id).mul hb)).div
      (continuousOn_const.sub (continuousOn_const.div continuousOn_id (fun x hmem =>
        (hx x hmem).ne')))
  intro x hmem
  have hdiv : (2:ℝ)/x < 1 :=
    (div_lt_iff₀ (hx x hmem)).mpr (by
      have hh : (6:ℝ) ≤ x := hmem
      linarith)
  exact (sub_pos.mpr hdiv).ne'

private theorem massIntegrand_bound :
    ∃ C : ℝ, ∀ᶠ x in atTop, |massIntegrand S x| ≤ C*x^(-2:ℤ) := by
  obtain ⟨C, hC, h⟩ := S.stationary.2.2.1
  refine ⟨4*Real.pi*C, ?_⟩
  filter_upwards [h, eventually_gt_atTop (0:ℝ)] with x hx hp
  rw [abs_of_nonneg (by positivity : 0 ≤ x^(-4:ℤ))] at hx
  rw [massIntegrand, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4*Real.pi*x^2)]
  calc
    4*Real.pi*x^2*|(S.S x).1 0 0| ≤ 4*Real.pi*x^2*(C*x^(-4:ℤ)) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by
      rw [show (4*Real.pi*x^2*(C*x^(-4:ℤ))) = (4*Real.pi*C)*(x^(2:ℤ)*x^(-4:ℤ)) by
        rw [zpow_ofNat]; ring, ← zpow_add₀ hp.ne']
      norm_num


private theorem lapseIntegrand_bound :
    ∃ C : ℝ, ∀ᶠ x in atTop, |lapseIntegrand S x| ≤ C*x^(-2:ℤ) := by
  obtain ⟨C, hC, h⟩ := S.stationary.2.2.1
  obtain ⟨D, hD, h'⟩ := S.stationary.2.2.2
  refine ⟨8*Real.pi*(C+D), ?_⟩
  filter_upwards [h, h', eventually_gt_atTop (5:ℝ)] with x hx hx' ht
  have hp : 0 < x := by linarith
  have h₁ : 1 ≤ x := by linarith
  have hl : (1/2:ℝ) ≤ 1-2/x := by
    have := (div_le_iff₀ hp).2 (show (2:ℝ) ≤ (1/2)*x by linarith)
    linarith
  have hL : 0 < 1-2/x := (by norm_num : (0:ℝ) < 1/2).trans_le hl
  have hz : x^(-4:ℤ) ≤ x^(-3:ℤ) := zpow_le_zpow_right₀ h₁ (by norm_num)
  rw [abs_of_nonneg (by positivity : 0 ≤ x^(-4:ℤ))] at hx
  rw [abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)),
    abs_of_nonneg (by positivity : 0 ≤ x^(-3:ℤ))] at hx'
  have hs : |(S.S x).1 1 1 - (S.S x).1 0 0| ≤ (C+D)*x^(-3:ℤ) := by
    have h00 := hx.trans (mul_le_mul_of_nonneg_left hz hC.le)
    have h11 := (le_add_of_nonneg_right (abs_nonneg (S.S x).2)).trans hx'
    have htri := abs_sub (a := (S.S x).1 1 1) (b := (S.S x).1 0 0)
    rw [add_mul]
    linarith only [htri, h00, h11]
  rw [lapseIntegrand, lapseNumerator, shift_deriv_right S ht, mul_zero, sub_zero,
    abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4*Real.pi*x),
    abs_of_pos hL]
  calc
    4*Real.pi*x*|(S.S x).1 1 1 - (S.S x).1 0 0|/(1-2/x) ≤
        (4*Real.pi*x*((C+D)*x^(-3:ℤ)))/(1/2) :=
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) hl).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by positivity)) (by norm_num))
    _ = _ := by
      rw [show (4*Real.pi*x*((C+D)*x^(-3:ℤ)))/(1/2) =
        (8*Real.pi*(C+D))*(x^(1:ℤ)*x^(-3:ℤ)) by simp only [zpow_one]; ring,
        ← zpow_add₀ hp.ne']
      norm_num

private theorem inverse_square_tail (f : ℝ → ℝ)
    (hc : ContinuousOn f (Ici 6))
    (hbound : ∃ K : ℝ, ∀ᶠ x in atTop, |f x| ≤ K * x^(-2:ℤ)) :
    ∃ C ≥ (0:ℝ), ∀ x > 6,
      |-(∫ y in Ioi x, f y)| ≤ C / x ∧
      HasDerivAt (fun z => -∫ y in Ioi z, f y) (f x) x ∧
      |f x| ≤ C / x^2 := by
  obtain ⟨K, hK⟩ := hbound
  obtain ⟨b, hb⟩ := eventually_atTop.mp hK
  obtain ⟨L, hL⟩ := isCompact_Icc.bddAbove_image
    (((continuousOn_id.pow 2).mul hc.abs).mono
      (show Icc (6:ℝ) b ⊆ Ici 6 from fun _ hx => hx.1))
  let C := max 0 (max K L)
  have hC : 0 ≤ C := le_max_left _ _
  have hpoint (x : ℝ) (hx : 6 ≤ x) : |f x| ≤ C / x^2 := by
    have hpos : 0 < x := (by norm_num : (0:ℝ) < 6).trans_le hx
    rcases le_total b x with hbx | hxb
    · have hk := hb x hbx
      rw [show x^(-2:ℤ) = (x^2)⁻¹ by rw [zpow_neg, zpow_ofNat]] at hk
      rw [div_eq_mul_inv]
      exact hk.trans (mul_le_mul_of_nonneg_right
        ((le_max_left K L).trans (le_max_right 0 _)) (by positivity))
    · apply (le_div_iff₀ (sq_pos_of_pos hpos)).2
      rw [mul_comm]
      exact (hL ⟨x, ⟨hx,hxb⟩, rfl⟩).trans ((le_max_right K L).trans (le_max_right 0 _))
  have hmajor (a : ℝ) (ha : 6 ≤ a) :
      IntegrableOn (fun y : ℝ => C / y^2) (Ioi a) ∧
      (∫ y in Ioi a, C / y^2) = C / a := by
    have ha₀ : 0 < a := (by norm_num : (0:ℝ) < 6).trans_le ha
    have he : EqOn (fun y : ℝ => y^(-2:ℝ)) (fun y => (y^2)⁻¹) (Ioi a) := by
      intro y hy
      change y^(-2:ℝ) = (y^2)⁻¹
      rw [Real.rpow_neg (ha₀.trans hy).le, Real.rpow_two]
    have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha₀).congr_fun
      he measurableSet_Ioi
    refine ⟨by simpa only [IntegrableOn, div_eq_mul_inv] using hi.const_mul C, ?_⟩
    simp only [div_eq_mul_inv, integral_const_mul]
    rw [← setIntegral_congr_fun measurableSet_Ioi he,
      integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) ha₀]
    norm_num [Real.rpow_neg ha₀.le]
  have hi (a : ℝ) (ha : 6 ≤ a) : IntegrableOn f (Ioi a) := by
    have hc' : ContinuousOn f (Ioi a) := hc.mono (fun _ hy => ha.trans (mem_Ioi.mp hy).le)
    refine (hmajor a ha).1.mono' (hc'.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    simpa only [Real.norm_eq_abs] using hpoint y (ha.trans (mem_Ioi.mp hy).le)
  refine ⟨C, hC, fun x hx => ⟨?_, ?_, hpoint x hx.le⟩⟩
  · rw [abs_neg, ← (hmajor x hx.le).2]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on ?_ (hmajor x hx.le).1
      measurableSet_Ioi (fun y hy => hpoint y (hx.trans (mem_Ioi.mp hy)).le))
    simpa only [IntegrableOn, Real.norm_eq_abs] using (hi x hx.le).norm
  · obtain ⟨a, ha, hax⟩ := exists_between hx
    have hc' : ContinuousOn f (Ioi a) := hc.mono (fun _ hy => ha.le.trans (mem_Ioi.mp hy).le)
    have hf : IntervalIntegrable f volume a x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hax.le).2
        ((hi a ha.le).mono_set Ioc_subset_Ioi_self)
    have h := intervalIntegral.integral_hasDerivAt_right hf
      (hc'.stronglyMeasurableAtFilter isOpen_Ioi x hax)
      (hc'.continuousAt (Ioi_mem_nhds hax))
    refine (h.sub_const (∫ y in Ioi a, f y)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hax] with t ht
    rw [← intervalIntegral.integral_Ioi_sub_Ioi (hi a ha.le) (le_of_lt ht)]
    ring

/-- The stationary bounds give inverse-radius decay of the profiles and
inverse-square decay of their radial derivatives throughout the exterior. -/
theorem static_profiles_exterior_decay :
    ∃ C ≥ (0:ℝ), ∀ x ≥ d.D,
      |Iprofile S x| ≤ C / x ∧ |Jprofile S x| ≤ C / x ∧
      |deriv (Iprofile S) x| ≤ C / x^2 ∧ |deriv (Jprofile S) x| ≤ C / x^2 := by
  obtain ⟨A, hA, hI⟩ := inverse_square_tail (massIntegrand S)
    (massIntegrand_continuous S) (massIntegrand_bound S)
  obtain ⟨B, _, hJ⟩ := inverse_square_tail (lapseIntegrand S)
    (lapseIntegrand_continuous S) (lapseIntegrand_bound S)
  refine ⟨max A B, hA.trans (le_max_left _ _), fun x hx => ?_⟩
  have hx' : 6 < x := (by linarith only [d.limits.1] : (6:ℝ) < d.D).trans_le hx
  have hx₀ : 0 ≤ x := (by norm_num : (0:ℝ) ≤ 6).trans hx'.le
  obtain ⟨hI₀,hI₁,hI₂⟩ := hI x hx'
  obtain ⟨hJ₀,hJ₁,hJ₂⟩ := hJ x hx'
  change HasDerivAt (Iprofile S) (massIntegrand S x) x at hI₁
  change HasDerivAt (Jprofile S) (lapseIntegrand S x) x at hJ₁
  rw [hI₁.deriv, hJ₁.deriv]
  exact ⟨hI₀.trans (div_le_div_of_nonneg_right (le_max_left _ _) hx₀),
    hJ₀.trans (div_le_div_of_nonneg_right (le_max_right _ _) hx₀),
    hI₂.trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg x)),
    hJ₂.trans (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg x))⟩

end QG.Scalar.Barriers
