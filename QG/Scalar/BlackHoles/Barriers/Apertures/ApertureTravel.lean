import QG.Canonical.BlackHoles.Aperture
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity

/-! Existence of the aperture travel law by inversion of the integrated
reciprocal rate on its controlled density interval. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.Aperture (Family Travel massRange)
open scoped Topology

namespace QG.Scalar.Barriers

theorem aperture_rate_bounds (d : Taper)
    (hr : statRate d ∈ Ioo (0 : ℝ) 0.0001)
    (ha : discrepancy d (0.0001*statRate d)) {m : ℝ} (hm : m ∈ Icc (0.97 : ℝ) 1.01) :
    0 < accepted d m ∧ accepted d m < 0.00011 := by
  have hm₀ : 0 < m := (by norm_num : (0 : ℝ) < 0.97).trans_le hm.1
  have hLo : (0.97 : ℝ)^2 ≤ m^2 := pow_le_pow_left₀ (by norm_num) hm.1 _
  have hHi : m^2 ≤ (1.01 : ℝ)^2 := pow_le_pow_left₀ hm₀.le hm.2 _
  have hLower : statRate d / (1.01 : ℝ)^2 ≤ statRate d / m^2 :=
    div_le_div_of_nonneg_left hr.1.le (sq_pos_of_pos hm₀) hHi
  have hUpper : statRate d / m^2 ≤ statRate d / (0.97 : ℝ)^2 :=
    div_le_div_of_nonneg_left hr.1.le (by norm_num) hLo
  have hLowNum : (0.98 : ℝ) * statRate d ≤ statRate d / m^2 := by
    apply le_trans _ hLower
    rw [div_eq_mul_inv, mul_comm (statRate d)]
    exact mul_le_mul_of_nonneg_right (by norm_num) hr.1.le
  have hHighNum : statRate d / m^2 ≤ (1.08 : ℝ) * statRate d := by
    apply hUpper.trans
    rw [div_eq_mul_inv, mul_comm (statRate d)]
    exact mul_le_mul_of_nonneg_right (by norm_num) hr.1.le
  have hδ := abs_le.mp (ha m hm)
  exact ⟨by linarith only [hr.1, hLowNum, hδ.1],
    by linarith only [hr.2, hHighNum, hδ.2]⟩

/-- The relative density exists through the full specified time interval,
with room at both endpoints for the ordinary derivative. -/
theorem apertureEvolution_exists (d : Taper)
    (hc : ContinuousOn (accepted d) (Ioi 0))
    (hr : statRate d ∈ Ioo (0 : ℝ) 0.0001)
    (ha : discrepancy d (0.0001*statRate d)) :
    ∃ f : ℝ → ℝ, f 0 = 1 ∧ ∀ y ∈ Icc (0 : ℝ) 200,
      f y ∈ Ioo (0.97 : ℝ) 1.01 ∧ HasDerivAt f (-accepted d (f y)) y := by
  let a : ℝ := 0.97
  let b : ℝ := 1.01
  let q : ℝ := 0.00011
  let U := Ioo a b
  let clamp (x : ℝ) := max a (min x b)
  let A (x : ℝ) := accepted d (clamp x)
  let g (x : ℝ) := (A x)⁻¹
  let T (x : ℝ) := ∫ s in x..1, g s
  let W := Ioo (T b) (T a)
  have hab : a < b := by norm_num [a,b]
  have hClamp (x : ℝ) : clamp x ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩
  have hClamp_eq {x : ℝ} (hx : x ∈ Icc a b) : clamp x = x := by
    simp only [clamp, min_eq_left hx.2, max_eq_right hx.1]
  have hA : Continuous A :=
    hc.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      (fun x => (by norm_num [a] : (0 : ℝ) < a).trans_le (hClamp x).1)
  have hBounds (x : ℝ) : 0 < A x ∧ A x < q :=
    aperture_rate_bounds d hr ha (hClamp x)
  have hg : Continuous g := hA.inv₀ (fun x => (hBounds x).1.ne')
  have hTd (x : ℝ) : HasDerivAt T (-g x) x :=
    intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable x 1)
      (hg.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuousAt
  have hTC : Continuous T := continuous_iff_continuousAt.mpr fun x => (hTd x).continuousAt
  have hT1 : T 1 = 0 := intervalIntegral.integral_same
  have hGap {x z : ℝ} (hxz : x ≤ z) : (z-x)*q⁻¹ ≤ T x - T z := by
    have hLow (s : ℝ) : q⁻¹ ≤ g s :=
      (inv_le_inv₀ (by norm_num [q]) (hBounds s).1).mpr (hBounds s).2.le
    have hInt := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => q⁻¹) (g := g)
      hxz intervalIntegrable_const (hg.intervalIntegrable x z) (fun s _ => hLow s)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hInt
    have hAdd := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hg.intervalIntegrable x z)
      (hg.intervalIntegrable z 1)
    change (∫ s in x..z, g s) + T z = T x at hAdd
    linarith only [hInt,hAdd]
  have hAnti : StrictAnti T := by
    intro x z hxz
    have hPos : 0 < (z-x)*q⁻¹ := mul_pos (sub_pos.mpr hxz) (by norm_num [q])
    exact sub_pos.mp (hPos.trans_le (hGap hxz.le))
  have hWlo : T b < 0 := by
    rw [← hT1]
    exact hAnti (by norm_num [b])
  have hWhi : 200 < T a := by
    have h := hGap (x := a) (z := 1) (by norm_num [a])
    rw [hT1, sub_zero] at h
    exact (by norm_num [a,q] : (200 : ℝ) < (1-a)*q⁻¹).trans_le h
  have hMapT : MapsTo T U W :=
    fun _ hx => ⟨hAnti hx.2, hAnti hx.1⟩
  have hSurj : SurjOn T U W := by
    intro y hy
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc' hab.le hTC.continuousOn
      (show y ∈ Icc (T b) (T a) from ⟨hy.1.le,hy.2.le⟩)
    have hna : a ≠ x := by
      intro heq
      rw [← heq] at he
      exact (ne_of_gt hy.2) he
    have hnb : x ≠ b := by
      intro heq
      rw [heq] at he
      exact (ne_of_lt hy.1) he
    exact ⟨x, ⟨hx.1.lt_of_ne hna,hx.2.lt_of_ne hnb⟩, he⟩
  let f := Function.invFunOn T U
  have hR : RightInvOn f T W := hSurj.rightInvOn_invFunOn
  have hL : LeftInvOn f T U := hAnti.injective.injOn.leftInvOn_invFunOn
  have hF : MapsTo f W U := hSurj.mapsTo_invFunOn
  have hImage : f '' W = U :=
    subset_antisymm hF.image_subset (fun x hx => ⟨T x,hMapT hx,hL hx⟩)
  have hFAnti : StrictAntiOn f W := by
    intro y hy z hz hyz
    by_contra! he
    have ht := hAnti.antitone he
    rw [hR hy, hR hz] at ht
    exact (not_le_of_gt hyz) ht
  have hFC {y : ℝ} (hy : y ∈ W) : ContinuousAt f y := by
    refine (show StrictMonoOn (β := ℝᵒᵈ) f W from hFAnti).continuousAt_of_image_mem_nhds
      (isOpen_Ioo.mem_nhds hy) ?_
    change f '' W ∈ 𝓝 (f y)
    rw [hImage]
    exact isOpen_Ioo.mem_nhds (hF hy)
  refine ⟨f, ?_, ?_⟩
  · rw [← hT1]
    exact hL (by norm_num [U,a,b])
  intro y hy
  have hWy : y ∈ W := ⟨hWlo.trans_le hy.1, hy.2.trans_lt hWhi⟩
  have hUy : f y ∈ U := hF hWy
  refine ⟨hUy, ?_⟩
  have hLocal : ∀ᶠ t in 𝓝 y, T (f t) = t := by
    filter_upwards [isOpen_Ioo.mem_nhds hWy] with t ht using hR ht
  have hd := HasDerivAt.of_local_left_inverse (hFC hWy) (hTd (f y))
    (neg_ne_zero.mpr (inv_ne_zero (hBounds (f y)).1.ne')) hLocal
  simpa only [g, A, inv_neg, inv_inv, hClamp_eq (Ioo_subset_Icc_self hUy)] using hd

/-- Assemble the pointwise evolution laws along all contributing masses of
the chosen schedule. -/
theorem apertureTravel_exists {F : Barrier} (E : Family F)
    (hcont : ∀ d, ContinuousOn (accepted d) (Ioi 0)) (s : Schedule)
    (hready : ∀ j ≥ s.floor, ∀ c ∈ massRange j,
      statRate (E.design c) ∈ Ioo (0 : ℝ) 0.0001 ∧
      discrepancy (E.design c) (0.0001*statRate (E.design c))) :
    ∃ b : Travel E s, ∀ j ≥ s.floor, ∀ c ∈ massRange j, ∀ y ∈ Icc (0 : ℝ) 200,
      b.density c y ∈ Ioo (0.97 : ℝ) 1.01 := by
  classical
  let Good (c : ℝ) := ∃ j ≥ s.floor, c ∈ massRange j
  have hChoose (c : ℝ) : ∃ f : ℝ → ℝ, Good c → f 0 = 1 ∧
      ∀ y ∈ Icc (0 : ℝ) 200, f y ∈ Ioo (0.97 : ℝ) 1.01 ∧
        HasDerivAt f (-accepted (E.design c) (f y)) y := by
    by_cases hc : Good c
    · obtain ⟨j,hj,hcj⟩ := hc
      obtain ⟨hr,ha⟩ := hready j hj c hcj
      obtain ⟨f,hf⟩ := apertureEvolution_exists (E.design c) (hcont _) hr ha
      exact ⟨f, fun _ => hf⟩
    · exact ⟨fun _ => 1, fun h => (hc h).elim⟩
  choose f hf using hChoose
  have hLaw (j : ℕ) (hj : j ≥ s.floor) (c : ℝ) (hc : c ∈ massRange j) :=
    hf c ⟨j,hj,hc⟩
  exact ⟨⟨f, fun j hj c hc => ⟨(hLaw j hj c hc).1, fun y hy => ((hLaw j hj c hc).2 y hy).2⟩⟩,
    fun j hj c hc y hy => ((hLaw j hj c hc).2 y hy).1⟩

end QG.Scalar.Barriers
