import QG.Scalar.Measurements.Stations.Ward.StationWardCurrent
import QG.Scalar.Measurements.Stations.Ward.StationWardConeWeight
import QG.Scalar.Measurements.Stations.Ward.StationWardRectangle

/-! Propagation through the two sides of a positive observation window. -/

noncomputable section

open Filter MeasureTheory Set QG.Scalar.Laboratory
open scoped ContDiff Interval Topology

namespace QG.Scalar.Measurements.Stations

open private angularSliceDeriv radialSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet
open private seedUpper_sliceU seedUpper_sliceR from QG.Scalar.Measurements.NullFaces.Charts.SeedUpperBondi

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {a b l d C t : ℝ} {E F E₀ F₀ : ℝ × ℝ → ℝ}

theorem StationWardCurrent.move (J : StationWardCurrent l d C E F E₀ F₀)
    (ht : t ∈ Ioc 0 l) (hb : 0 < b) (hbd : b ≤ d)
    {σ : ℝ} (hs : |σ| = 1) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (pos : ∀ p, 0 ≤ u p) (speed : ∀ p, |radialSliceDeriv u p| ≤ σ * angularSliceDeriv u p)
    (rim : ∀ s ∈ Icc 0 t, u (s,b) = 0) :
    σ * (∫ x in (0:ℝ)..b, u (0,x) * E₀ (0,x)) ≤
      Real.exp (σ*C*t) * σ * ∫ x in (0:ℝ)..b, u (t,x) * E₀ (t,x) := by
  let w := fun p : ℝ × ℝ => Real.exp (σ*C*p.1) * (σ * u p)
  have hw : ContDiff ℝ 1 w :=
    ((contDiff_const.mul contDiff_fst).exp).mul (contDiff_const.mul hu)
  have sub : Icc (0:ℝ) t ×ˢ Icc (0:ℝ) b ⊆ Icc 0 l ×ˢ Icc 0 d :=
    prod_mono (Icc_subset_Icc_right ht.2) (Icc_subset_Icc_right hbd)
  have h := stationWardRectangle ht.1 hb
    (fun p => w p * E p) (fun p => w p * F p) (fun p => w p * E₀ p) (fun p => w p * F₀ p)
    (fun _ => 0)
    (hw.continuous.continuousOn.mul (J.energy.mono sub))
    (hw.continuous.continuousOn.mul (J.flux.mono sub)) continuousOn_const
    (fun s hs => by rw [J.axis s (Icc_subset_Icc_right ht.2 hs),mul_zero])
    (fun s hs => by simp only [w, rim s hs, mul_zero,zero_mul])
    (fun p hp hx => by
      obtain ⟨he,hf⟩ := J.rep p (sub hp) hx
      exact ⟨by rw [he], by rw [hf]⟩)
    (fun p hp hx => by
      obtain ⟨he,hf⟩ := J.reg p (sub hp) hx
      exact ⟨hw.contDiffAt.mul he,hw.contDiffAt.mul hf⟩)
    (fun p hp hx => J.multiplier hs hu pos speed p (sub hp) hx)
  simpa only [w, mul_zero, Real.exp_zero,one_mul,mul_assoc,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_zero,add_zero] using h

private theorem wardRestrictedIntegral {r : ℝ} (hr : 0 < r) (hb : r ≤ b)
    {f u : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 b)) (hu : Continuous u)
    (pos : ∀ x ∈ Ioo 0 b, 0 ≤ f x) (h : ∀ x, u x ∈ Icc 0 1)
    (one : ∀ x ≤ r, u x = 1) :
    (∫ x in (0:ℝ)..r, f x) ≤ (∫ x in (0:ℝ)..b, u x * f x) ∧
      (∫ x in (0:ℝ)..b, u x * f x) ≤ ∫ x in (0:ℝ)..b, f x := by
  have hb₀ := hr.le.trans hb
  have hi := (hu.continuousOn.mul hf).intervalIntegrable_of_Icc (μ := volume) hb₀
  refine ⟨?_,intervalIntegral.integral_mono_on_of_le_Ioo hb₀ hi
    (hf.intervalIntegrable_of_Icc hb₀) (fun x hx => mul_le_of_le_one_left (pos x hx) (h x).2)⟩
  calc
    _ = ∫ x in (0:ℝ)..r, u x * f x := by
      apply intervalIntegral.integral_congr_Ioo_of_le hr.le
      intro x hx
      change f x = u x * f x
      rw [one x hx.2.le, one_mul]
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hb₀,
        integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_set ((intervalIntegrable_iff_integrableOn_Ioo_of_le hb₀).mp hi) ?_
        (Eventually.of_forall (fun _ hx => Ioo_subset_Ioo_right hb hx))
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact mul_nonneg (h x).1 (pos x hx)

theorem StationWardCurrent.inner (J : StationWardCurrent l d C E F E₀ F₀)
    (hC : 0 ≤ C) (ha : 0 < a) (hab : a + l < b) (hbd : b ≤ d) (ht : t ∈ Ioc 0 l) :
    (∫ x in (0:ℝ)..a, E₀ (0,x)) ≤ Real.exp (C*l) * ∫ x in (0:ℝ)..b, E₀ (t,x) := by
  have hl := ht.1.trans_le ht.2
  have h₀ : (0:ℝ) ∈ Icc 0 l := ⟨le_rfl,hl.le⟩
  have ht' := Ioc_subset_Icc_self ht
  have h := (lt_add_of_pos_right a hl).trans hab
  have hb := ha.trans h
  obtain ⟨u,_,hu,_,speed,initial,rim⟩ :=
    stationWardConeWeight hl hab (lt_add_one (b+l))
  have compare := J.move ht hb hbd (abs_one : |(1:ℝ)| = 1) hu (fun p => (speed p).1.1)
    (fun p => by rw [one_mul]; exact (speed p).2.2.1)
    (fun s hs => (rim s (Icc_subset_Icc_right ht.2 hs)).1)
  simp only [one_mul, mul_one] at compare
  have lower := (wardRestrictedIntegral ha h.le (J.slice h₀ hbd)
    (hu.continuous.comp (continuous_const.prodMk continuous_id))
    (fun x hx => J.density ⟨h₀,Icc_subset_Icc_right hbd (Ioo_subset_Icc_self hx)⟩ hx.1)
    (fun x => (speed (0,x)).1) (fun x hx => (initial x hx).1)).1
  have top := (J.slice ht' hbd).intervalIntegrable_of_Icc (μ := volume) hb.le
  refine lower.trans (compare.trans ?_)
  have hTop : 0 ≤ ∫ x in (0:ℝ)..b, E₀ (t,x) := by
    rw [intervalIntegral.integral_of_le hb.le]
    exact setIntegral_nonneg measurableSet_Ioc (fun x hx =>
      J.density ⟨ht', Icc_subset_Icc_right hbd (Ioc_subset_Icc_self hx)⟩ hx.1)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hC)) hTop)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have ucont : Continuous (fun x => u (t,x)) :=
    hu.continuous.comp (continuous_const.prodMk continuous_id)
  refine intervalIntegral.integral_mono_on_of_le_Ioo hb.le (top.continuousOn_mul ucont.continuousOn)
    top ?_
  intro x hx
  exact mul_le_of_le_one_left
    (J.density ⟨ht',Icc_subset_Icc_right hbd (Ioo_subset_Icc_self hx)⟩ hx.1) (speed _).1.2

private theorem wardBackward (J : StationWardCurrent l d C E F E₀ F₀)
    (ht : t ∈ Ioc 0 l) (hd : 0 < d)
    {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ 1 u)
    (pos : ∀ p, 0 ≤ u p) (speed : ∀ p, |radialSliceDeriv u p| ≤ -angularSliceDeriv u p)
    (rim : ∀ s ∈ Icc 0 t, u (s,d) = 0) :
    (∫ x in (0:ℝ)..d, u (t,x) * E₀ (t,x)) ≤
      Real.exp (C*t) * ∫ x in (0:ℝ)..d, u (0,x) * E₀ (0,x) := by
  have h := J.move ht hd le_rfl (show |(-1:ℝ)| = 1 by norm_num) hu pos
    (fun p => by rw [neg_one_mul]; exact speed p) rim
  simp only [one_mul,neg_mul,mul_neg_one,neg_le_neg_iff,Real.exp_neg] at h
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mp h

/-- In the reverse direction the cost of a time slice is paid on a larger cut. -/
theorem StationWardCurrent.outer (J : StationWardCurrent l d C E F E₀ F₀)
    (hC : 0 ≤ C) (hb : 0 < b) (hbd : b + l < d) (ht : t ∈ Ioc 0 l) :
    (∫ x in (0:ℝ)..b, E₀ (t,x)) ≤ Real.exp (C*l) * ∫ x in (0:ℝ)..d, E₀ (0,x) := by
  have hl := ht.1.trans_le ht.2
  have h₀ : (0:ℝ) ∈ Icc 0 l := ⟨le_rfl,hl.le⟩
  have ht' := Ioc_subset_Icc_self ht
  have h := (lt_add_of_pos_right b hl).trans hbd
  have hd := hb.trans h
  obtain ⟨u,_,hu,_,speed,initial,rim⟩ :=
    stationWardConeWeight hl hbd (lt_add_one (d+l))
  let v (p : ℝ × ℝ) := u (t-p.1,p.2)
  have hv : ContDiff ℝ 1 v :=
    hu.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  have hv' (p : ℝ × ℝ) : |radialSliceDeriv v p| ≤ -angularSliceDeriv v p := by
    have hu' := seedUpper_sliceU (hu.differentiable_one (t-p.1,p.2))
    have heq : angularSliceDeriv v p = -angularSliceDeriv u (t-p.1,p.2) := by
      apply (seedUpper_sliceU (hv.differentiable_one p)).unique
      simpa only [Function.comp_def,Pi.sub_apply,zero_sub,mul_neg,mul_one] using
        hu'.comp p.1 ((hasDerivAt_const p.1 t).sub (hasDerivAt_id' p.1))
    rw [heq, neg_neg]
    exact (speed (t-p.1,p.2)).2.2.1
  have move := wardBackward J ht hd hv (fun p => (speed (t-p.1,p.2)).1.1) hv'
    (fun s hs => (rim (t-s) ⟨sub_nonneg.mpr hs.2,
      (sub_le_self t hs.1).trans ht.2⟩).1)
  have lower := (wardRestrictedIntegral hb h.le (J.slice ht' le_rfl)
    (hv.continuous.comp (continuous_const.prodMk continuous_id))
    (fun x hx => J.density ⟨ht',Ioo_subset_Icc_self hx⟩ hx.1)
    (fun x => (speed (t-t,x)).1) (fun x hx => by
      change u (t-t,x) = 1
      rw [sub_self]
      exact (initial x hx).1)).1
  have cost : 0 ≤ ∫ x in (0:ℝ)..d, E₀ (0,x) := by
    rw [intervalIntegral.integral_of_le hd.le]
    exact setIntegral_nonneg measurableSet_Ioc (fun x hx =>
      J.density ⟨h₀,Ioc_subset_Icc_self hx⟩ hx.1)
  refine lower.trans (move.trans ?_)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hC)) cost)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have vc : Continuous (fun x => v (0,x)) :=
    hv.continuous.comp (continuous_const.prodMk continuous_id)
  have top := (J.slice h₀ le_rfl).intervalIntegrable_of_Icc (μ := volume) hd.le
  refine intervalIntegral.integral_mono_on_of_le_Ioo hd.le
    (top.continuousOn_mul vc.continuousOn) top ?_
  intro x hx
  exact mul_le_of_le_one_left (J.density ⟨h₀,Ioo_subset_Icc_self hx⟩ hx.1)
    (speed (t-0,x)).1.2

/-- Compact initial data leave a zero lateral trace on the integration rectangle. -/
theorem StationWardCurrent.quiet (J : StationWardCurrent l d C E F E₀ F₀)
    (ha : 0 < a) (hab : a + l < b) (hbd : b + l < d)
    (support : ∀ x ∈ Ioo a d, E (0,x) = 0) (ht : t ∈ Icc 0 l) : E (t,b) = 0 := by
  have hl := ht.1.trans ht.2
  have h₀ : (0:ℝ) ∈ Icc 0 l := ⟨le_rfl,hl⟩
  have h := (le_add_of_nonneg_right hl).trans_lt hab
  have hb := ha.trans h
  have bd := (le_add_of_nonneg_right hl).trans_lt hbd
  have hd := hb.trans bd
  rcases ht.1.eq_or_lt with rfl | ht₀
  · exact support b ⟨h,bd⟩
  obtain ⟨_,v,_,hv,speed,initial,rim⟩ := stationWardConeWeight (ht₀.trans_le ht.2) hab hbd
  have move := wardBackward J ⟨ht₀,ht.2⟩ hd hv (fun p => (speed p).2.1.1)
    (fun p => (speed p).2.2.2)
    (fun s hs => (rim s (Icc_subset_Icc_right ht.2 hs)).2.2)
  have zero : (∫ x in (0:ℝ)..d, v (0,x) * E₀ (0,x)) = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..d, (0:ℝ) := by
        apply intervalIntegral.integral_congr_Ioo_of_le hd.le
        intro x hx
        change v (0,x) * E₀ (0,x) = 0
        rcases le_or_gt x a with hx' | hx'
        · rw [(initial x hx').2, zero_mul]
        · rw [(J.rep (0,x) ⟨h₀,Ioo_subset_Icc_self hx⟩ hx.1).1,
            support x ⟨hx',hx.2⟩, mul_zero]
      _ = _ := by simp
  rw [zero,mul_zero] at move
  let g (x : ℝ) := v (t,x) * E₀ (t,x)
  have cont : ContinuousOn g (Icc 0 d) :=
    (hv.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.mul
      (J.slice ht le_rfl)
  have pos (x : ℝ) (hx : x ∈ Ioc 0 d) : 0 ≤ g x :=
    mul_nonneg (speed _).2.1.1 (J.density ⟨ht,Ioc_subset_Icc_self hx⟩ hx.1)
  have eq : g b = E (t,b) := by
    unfold g
    rw [(rim t ht).2.1,one_mul,(J.rep (t,b) ⟨ht,hb.le,bd.le⟩ hb).1]
  rw [← eq]
  refine le_antisymm ?_ (pos b ⟨hb,bd.le⟩)
  by_contra! hpos
  have low := intervalIntegral.integral_pos hd cont pos ⟨b,⟨hb.le,bd.le⟩,hpos⟩
  exact low.not_ge move

end QG.Scalar.Measurements.Stations
