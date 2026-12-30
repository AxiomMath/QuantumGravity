import QG.ScalarModel.BlackHoles.Retarded
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Smooth radial primitives of the stationary stress, including the
removable zero of the lapse denominator at radius two. -/

noncomputable section

open Set Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.Null (Block2)
open scoped Topology ContDiff

namespace QG.Scalar.Barriers

private theorem smoothTail {f : ℝ → ℝ} {c : ℝ}
    (hs : ContDiffOn ℝ ∞ f (Ioi c)) (hi : ∀ a > c, IntegrableOn f (Ioi a)) :
    ContDiffOn ℝ ∞ (fun x => -∫ y in Ioi x, f y) (Ioi c) ∧
      ∀ x ∈ Ioi c, HasDerivAt (fun x => -∫ y in Ioi x, f y) (f x) x := by
  have hd (x : ℝ) (hx : c < x) :
      HasDerivAt (fun x => -∫ y in Ioi x, f y) (f x) x := by
    obtain ⟨a, ha, hax⟩ := exists_between hx
    have hsub : Ioi a ⊆ Ioi c := Ioi_subset_Ioi ha.le
    have hc := hs.continuousOn.mono hsub
    have hf : IntervalIntegrable f volume a x :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hax.le).2
        ((hi a ha).mono_set Ioc_subset_Ioi_self)
    have h := intervalIntegral.integral_hasDerivAt_right hf
      (hc.stronglyMeasurableAtFilter isOpen_Ioi x hax)
      (hc.continuousAt (Ioi_mem_nhds hax))
    refine (h.sub_const (∫ y in Ioi a, f y)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hax] with t ht
    rw [← intervalIntegral.integral_Ioi_sub_Ioi (hi a ha) (le_of_lt ht)]
    ring
  refine ⟨(contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).2 ⟨?_, ?_⟩, hd⟩
  · exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · exact hs.congr (fun x hx => (hd x hx).deriv)

private def raySegment (b x t : ℝ) := b + t*(x-b)

private theorem raySegment_mem {a b x z t : ℝ}
    (hb : b ∈ Icc a z) (hx : x ∈ Icc a z) (ht : t ∈ Icc 0 1) :
    raySegment b x t ∈ Icc a z := by
  have h := (convex_Icc a z) hb hx (sub_nonneg.mpr ht.2) ht.1
    (sub_add_cancel (1:ℝ) t)
  convert h using 1
  simp only [raySegment, smul_eq_mul]
  ring

private def dividedJet (f : ℝ → ℝ) (b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, t^n * iteratedDeriv (n+1) f (raySegment b x t)

private theorem dividedJet_derivative {f : ℝ → ℝ} {c b x : ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi c)) (hb : c < b) (hx : c < x) (n : ℕ) :
    HasDerivAt (dividedJet f b n) (dividedJet f b (n+1) x) x := by
  obtain ⟨a, ha, hamin⟩ := exists_between (lt_min hb hx)
  let z := max b x + 1
  have hbx : b ∈ Icc a z :=
    ⟨(hamin.trans_le (min_le_left _ _)).le, (le_max_left b x).trans (by dsimp [z]; linarith)⟩
  have hax : x ∈ Ioo a z :=
    ⟨hamin.trans_le (min_le_right _ _), (le_max_right b x).trans_lt (by dsimp [z]; linarith)⟩
  have hs : Ioo a z ∈ 𝓝 x := isOpen_Ioo.mem_nhds hax
  have hcont (j : ℕ) : ContDiffOn ℝ ∞ (iteratedDeriv j f) (Ioi c) := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hf
    | succ j ih =>
        rw [iteratedDeriv_succ]
        exact ih.deriv_of_isOpen isOpen_Ioi (by simp)
  have hc (j : ℕ) (w : ℝ) (hw : w ∈ Ioo a z) :
      ContinuousOn (fun t : ℝ => t^j * iteratedDeriv (j+1) f (raySegment b w t)) (Icc 0 1) :=
    ((continuous_id.pow j).continuousOn).mul
      ((hcont (j+1)).continuousOn.comp (by unfold raySegment; fun_prop)
        (fun t ht => ha.trans_le (raySegment_mem hbx ⟨hw.1.le, hw.2.le⟩ ht).1))
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    ((hcont (n+1+1)).continuousOn.norm.mono (show Icc a z ⊆ Ioi c from fun w hw =>
      ha.trans_le hw.1))
  have hdom (t : ℝ) (ht : t ∈ Ioc 0 1) (w : ℝ) (hw : w ∈ Ioo a z) :
      ‖t^(n+1) * iteratedDeriv (n+1+1) f (raySegment b w t)‖ ≤ max 0 C := by
    have h₀ : 0 ≤ t := ht.1.le
    have h₁ : ‖t‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h₀]; exact ht.2
    rw [norm_mul, norm_pow]
    have hbnd : ‖iteratedDeriv (n+1+1) f (raySegment b w t)‖ ≤ C :=
      hC ⟨raySegment b w t, raySegment_mem hbx ⟨hw.1.le, hw.2.le⟩ ⟨h₀, ht.2⟩, rfl⟩
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) h₁)).trans
      (hbnd.trans (le_max_right _ _))
  have hder (t : ℝ) (ht : t ∈ Ioc 0 1) (w : ℝ) (hw : w ∈ Ioo a z) :
      HasDerivAt (fun v => t^n * iteratedDeriv (n+1) f (raySegment b v t))
        (t^(n+1) * iteratedDeriv (n+1+1) f (raySegment b w t)) w := by
    have hmem : raySegment b w t ∈ Ioi c :=
      ha.trans_le (raySegment_mem hbx ⟨hw.1.le, hw.2.le⟩ ⟨ht.1.le, ht.2⟩).1
    have hd := ((hcont (n+1)).contDiffAt (Ioi_mem_nhds hmem)).differentiableAt
      (by simp)
    have hline : HasDerivAt (fun v => raySegment b v t) t w := by
      simpa [raySegment] using (((hasDerivAt_id' w).sub_const b).const_mul t).const_add b
    have hh := (hd.hasDerivAt.comp w hline).const_mul (t^n)
    rw [← iteratedDeriv_succ] at hh
    exact hh.congr_deriv (by rw [pow_succ]; ring)
  unfold dividedJet
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => max 0 C) hs ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs] with w hw
    rw [uIoc_of_le zero_le_one]
    exact ((hc n w hw).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact (hc n x hax).intervalIntegrable_of_Icc zero_le_one
  · rw [uIoc_of_le zero_le_one]
    exact ((hc (n+1) x hax).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le zero_le_one]
    exact ae_of_all _ hdom
  · rw [uIoc_of_le zero_le_one]
    exact ae_of_all _ hder

private theorem smoothDividedJet {f : ℝ → ℝ} {c b : ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi c)) (hb : c < b) :
    ContDiffOn ℝ ∞ (dividedJet f b 0) (Ioi c) := by
  refine contDiffOn_infty.mpr (fun k => ?_)
  suffices ∀ n, ContDiffOn ℝ k (dividedJet f b n) (Ioi c) by exact this 0
  induction k with
  | zero =>
      intro n
      exact contDiffOn_zero.mpr (fun x hx =>
        (dividedJet_derivative hf hb hx n).continuousAt.continuousWithinAt)
  | succ k ih =>
      intro n
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
      refine ⟨fun x hx => (dividedJet_derivative hf hb hx n).differentiableAt.differentiableWithinAt,
        by simp, (ih (n+1)).congr (fun x hx => (dividedJet_derivative hf hb hx n).deriv)⟩

private theorem dividedJet_factor {f : ℝ → ℝ} {c b x : ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi c)) (hb : c < b) (hx : c < x) :
    f x - f b = (x-b)*dividedJet f b 0 x := by
  have hmem (t : ℝ) (ht : t ∈ Icc 0 1) : raySegment b x t ∈ Ioi c :=
    (lt_min hb hx).trans_le
      (raySegment_mem (a := min b x) (z := max b x)
        ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ ht).1
  have hd (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (fun s => f (raySegment b x s)) ((x-b)*deriv f (raySegment b x t)) t := by
    have hl : HasDerivAt (raySegment b x) (x-b) t := by
      change HasDerivAt (fun s => b + s*(x-b)) (x-b) t
      simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (x-b)).const_add b
    have hfd := (hf.contDiffAt (Ioi_mem_nhds (hmem t ht))).differentiableAt (by simp)
    exact (hfd.hasDerivAt.comp t hl).congr_deriv (mul_comm _ _)
  have hc : ContinuousOn (fun t => (x-b)*deriv f (raySegment b x t)) (Icc 0 1) :=
    continuousOn_const.mul ((hf.deriv_of_isOpen (m := ∞) isOpen_Ioi (by simp)).continuousOn.comp
      (by unfold raySegment; fun_prop) hmem)
  rw [dividedJet]
  simp only [pow_zero, one_mul, zero_add, iteratedDeriv_one, ← intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (by simpa only [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using ht))
    (hc.intervalIntegrable_of_Icc zero_le_one)]
  congr 1 <;> simp [raySegment]

private theorem tail_integrable_of_rpow {f : ℝ → ℝ} {c : ℝ}
    (hcont : ContinuousOn f (Ioi c))
    (hbound : ∃ C : ℝ, ∀ᶠ x in atTop, |f x| ≤ C*x^(-2:ℤ)) :
    ∀ a > c, IntegrableOn f (Ioi a) := by
  obtain ⟨C, hC⟩ := hbound
  have hO : f =O[atTop] (fun x : ℝ => x^(-2:ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hC, eventually_gt_atTop (0:ℝ)] with x hx hp
    simpa only [Real.norm_eq_abs, ← Real.rpow_intCast, Int.cast_neg, Int.cast_ofNat,
      abs_of_nonneg (Real.rpow_nonneg hp.le _)] using hx
  intro a ha
  have hcont' : ContinuousOn f (Ici a) := hcont.mono (fun _ hx => ha.trans_le hx)
  have hlocal := hcont'.locallyIntegrableOn (μ := volume) measurableSet_Ici
  exact (hlocal.integrableOn_of_isBigO_atTop hO
    (integrableAtFilter_rpow_atTop_iff.mpr (by norm_num))).mono_set Ioi_subset_Ici_self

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

theorem static_shift_smooth : ContDiff ℝ ∞ S.b := by
  have h := contDiff_infty.mpr S.shift.2.1
  have hh : (fun r => 1 - 2*((1-S.b r)/2)) = S.b := by ext r; ring
  rw [← hh]
  exact contDiff_const.sub (contDiff_const.mul h)

private theorem shift_deriv_left {x : ℝ} (hx : x < 3) : deriv S.b x = 0 := by
  refine ((hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Iio_mem_nhds hx] with y hy
  have h := S.shift.2.2.2.1 y hy.le
  linarith

private theorem shift_deriv_right {x : ℝ} (hx : 5 < x) : deriv S.b x = 0 := by
  refine ((hasDerivAt_const x (-1:ℝ)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hx] with y hy
  have h := S.shift.2.2.2.2 y hy.le
  linarith

private theorem massIntegrand_smooth : ContDiffOn ℝ ∞ (massIntegrand S) (Ioi d.collar) :=
  ((contDiffOn_const.mul (contDiffOn_id.pow 2)).mul (stressEntry_smooth S 0 0))

private theorem lapseNumerator_smooth : ContDiffOn ℝ ∞ (lapseNumerator S) (Ioi d.collar) :=
  (contDiffOn_const.mul contDiffOn_id |>.mul
    ((stressEntry_smooth S 1 1).sub (stressEntry_smooth S 0 0))).sub
    ((contDiffOn_const.mul contDiffOn_id).mul ((static_shift_smooth S).deriv' (n := ∞)).contDiffOn)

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

private def lapseIntegrand (x : ℝ) : ℝ := lapseNumerator S x/(1-2/x)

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

/-- The integrated energy profile is smooth on the whole stationary collar,
with derivative given by the energy integrand. -/
theorem static_Iprofile_regular :
    ContDiffOn ℝ ∞ (Iprofile S) (Ioi d.collar) ∧
      ∀ x ∈ Ioi d.collar, HasDerivAt (Iprofile S) (4*Real.pi*x^2*(S.S x).1 0 0) x :=
  smoothTail (massIntegrand_smooth S)
    (tail_integrable_of_rpow (massIntegrand_smooth S).continuousOn (massIntegrand_bound S))

/-- The collar lapse profile is smooth provided the two diagonal mixed
stress entries agree at the horizon. The numerator is divided by its
simple radial factor before integrating; a single value has zero measure. -/
theorem static_Jprofile_regular
    (hdiag : (S.S 2).1 1 1 = (S.S 2).1 0 0) :
    ContDiffOn ℝ ∞ (Jprofile S) (Ioi d.collar) := by
  have hc : d.collar < 2 := d.limits.2.2
  have hz : lapseNumerator S 2 = 0 := by
    rw [lapseNumerator, hdiag, sub_self, mul_zero, shift_deriv_left S (by norm_num),
      mul_zero, sub_zero]
  let j (x : ℝ) := x * dividedJet (lapseNumerator S) 2 0 x
  have hjs : ContDiffOn ℝ ∞ j (Ioi d.collar) :=
    contDiffOn_id.mul (smoothDividedJet (lapseNumerator_smooth S) hc)
  have heq (x : ℝ) (hx : x ∈ Ioi d.collar) (hn : x ≠ 2) : j x = lapseIntegrand S x := by
    have hcollar : 0 < d.collar := by linarith only [d.limits.2.1]
    have hx₀ : 0 < x := hcollar.trans hx
    have he := dividedJet_factor (lapseNumerator_smooth S) hc hx
    rw [hz, sub_zero] at he
    rw [lapseIntegrand, he]
    dsimp only [j]
    field_simp [hx₀.ne', sub_ne_zero.mpr hn]
  have hjb : ∃ C : ℝ, ∀ᶠ x in atTop, |j x| ≤ C*x^(-2:ℤ) := by
    obtain ⟨C, hC⟩ := lapseIntegrand_bound S
    refine ⟨C, ?_⟩
    filter_upwards [hC, eventually_gt_atTop (2:ℝ)] with x hx hx₂
    rwa [heq x (hc.trans hx₂) hx₂.ne']
  have hs := (smoothTail hjs (tail_integrable_of_rpow hjs.continuousOn hjb)).1
  apply hs.congr
  intro x hx
  unfold Jprofile
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (volume.ae_ne (2:ℝ))] with y hy hn
  exact (heq y ((mem_Ioi.mp hx).trans (mem_Ioi.mp hy)) hn).symm

open scoped Matrix in
/-- At unit mass the advanced metric lowers the stationary stress through
the horizon. Its symmetry gives the cancellation needed by the lapse. -/
theorem static_Jprofile_regular_of_horizon_symm
    (h : ((!![0, 1; 1, 0] : Block2) * (S.S 2).1).IsSymm) :
    ContDiffOn ℝ ∞ (Jprofile S) (Ioi d.collar) := by
  apply static_Jprofile_regular S
  simpa [Matrix.mul_apply, Fin.sum_univ_two] using h.apply 1 0

private theorem profile_bounded {f : ℝ → ℝ} {c a : ℝ}
    (hc : c < a) (hs : ContinuousOn f (Ioi c)) (hlim : Tendsto f atTop (𝓝 0)) :
    ∃ K > (0:ℝ), ∀ x ≥ a, |f x| ≤ K := by
  have hnear : ∀ᶠ x in atTop, |f x| < 1 := hlim.abs.eventually_lt_const
    (by norm_num : |(0:ℝ)| < 1)
  obtain ⟨b, hb⟩ := eventually_atTop.mp hnear
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (hs.abs.mono (show Icc a b ⊆ Ioi c from fun x hx => hc.trans_le hx.1))
  refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun x hx => ?_⟩
  rcases le_total b x with hb' | hb'
  · exact (hb _ hb').le.trans (le_max_left _ _)
  · exact (hC ⟨x, ⟨hx, hb'⟩, rfl⟩).trans (le_max_right _ _)

/-- The two stationary primitives are uniformly bounded away from the
inner edge, with constants fixed by the stationary design and radius. -/
theorem static_profiles_bounded (hdiag : (S.S 2).1 1 1 = (S.S 2).1 0 0)
    {a : ℝ} (ha : d.collar < a) :
    ∃ K > (0:ℝ), ∀ x ≥ a, |Iprofile S x| ≤ K ∧ |Jprofile S x| ≤ K := by
  have hI₀ : Tendsto (Iprofile S) atTop (𝓝 0) := by
    change Tendsto (fun x => -∫ y in Ioi x, massIntegrand S y) atTop (𝓝 0)
    simpa only [id_eq, neg_zero] using
      (tendsto_integral_Ioi_zero (f := massIntegrand S) tendsto_id).neg
  have hJ₀ : Tendsto (Jprofile S) atTop (𝓝 0) := by
    change Tendsto (fun x => -∫ y in Ioi x, lapseIntegrand S y) atTop (𝓝 0)
    simpa only [id_eq, neg_zero] using
      (tendsto_integral_Ioi_zero (f := lapseIntegrand S) tendsto_id).neg
  obtain ⟨A, hA, hIa⟩ := profile_bounded ha (static_Iprofile_regular S).1.continuousOn hI₀
  obtain ⟨B, _, hJa⟩ := profile_bounded ha (static_Jprofile_regular S hdiag).continuousOn hJ₀
  exact ⟨max A B, hA.trans_le (le_max_left _ _), fun x hx =>
    ⟨(hIa x hx).trans (le_max_left _ _), (hJa x hx).trans (le_max_right _ _)⟩⟩

end QG.Scalar.Barriers
