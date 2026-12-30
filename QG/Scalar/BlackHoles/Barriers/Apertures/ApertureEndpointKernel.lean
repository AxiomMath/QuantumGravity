import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureOpticsKernel

/-! Bounds on the optical kernel as the read radius varies at fixed emission time. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.BH (ahead Barrier Schedule)
open QG.Canonical.Aperture
open scoped Topology

namespace QG.Scalar.Barriers

private theorem ahead_increment {p z : ℝ} (hp : 0 < p) (hpz : p ≤ z) (a : ℝ) :
    ahead z a - ahead p a ∈ Icc (-2 * Real.log (z/p)) (Real.log (z/p)) := by
  have hz := hp.trans_le hpz
  have hd : 0 ≤ (z-p)/z := div_nonneg (sub_nonneg.mpr hpz) hz.le
  have hratio : (z-p)/z ≤ Real.log (z/p) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hp hz)
    rw [Real.log_div hp.ne' hz.ne'] at h
    rw [Real.log_div hz.ne' hp.ne', sub_div, div_self hz.ne']
    linarith
  have hlog := hd.trans hratio
  by_cases ha : 0 ≤ a
  · have hx : 0 < 1 + a/p := by positivity
    have hy : 0 < 1 + a/z := by positivity
    have hlo : Real.log (1+a/z) ≤ Real.log (1+a/p) :=
      Real.log_le_log hy (by linarith [div_le_div_of_nonneg_left ha hp hpz])
    have hhi : Real.log (1+a/p) - Real.log (1+a/z) ≤ Real.log (z/p) := by
      rw [← Real.log_div hx.ne' hy.ne']
      apply Real.log_le_log (div_pos hx hy)
      apply (div_le_div_iff₀ hy hp).mpr
      calc
        (1+a/p)*p = p+a := by field_simp
        _ ≤ z+a := by linarith
        _ = z*(1+a/z) := by field_simp
    have hpa : 0 < p+a := add_pos_of_pos_of_nonneg hp ha
    have hza : 0 < z+a := add_pos_of_pos_of_nonneg hz ha
    have he : z/(z+a) - p/(p+a) = (a/(p+a))*((z-p)/(z+a)) := by field_simp; ring
    have hnonneg : 0 ≤ z/(z+a) - p/(p+a) := by rw [he]; positivity
    have hrec : z/(z+a) - p/(p+a) ≤ (z-p)/z := by
      rw [he]
      exact (mul_le_of_le_one_left (by positivity)
        ((div_le_one hpa).mpr (le_add_of_nonneg_left hp.le))).trans
        (div_le_div_of_nonneg_left (sub_nonneg.mpr hpz) hz (le_add_of_nonneg_right ha))
    rw [ahead, ahead, ite_eq_left ha, ite_eq_left ha]
    exact ⟨by linarith, by linarith⟩
  · have ha' := le_of_not_ge ha
    have hdiv := div_le_div_of_nonneg_left (neg_nonneg.mpr ha') hp hpz
    simp only [neg_div] at hdiv
    have hm : 1+a/p ≤ 1+a/z := by linarith
    rw [ahead, ahead, ite_eq_right ha, ite_eq_right ha]
    refine ⟨?_, ?_⟩
    · have hmono : max 0 (1+a/p) ≤ max 0 (1+a/z) := max_le_max le_rfl hm
      linarith
    · apply le_trans _ hratio
      by_cases h : 0 ≤ 1+a/p
      · have he : (1+a/z) - (1+a/p) = (-a/p)*((z-p)/z) := by field_simp; ring
        rw [max_eq_right (h.trans hm), max_eq_right h, he]
        exact mul_le_of_le_one_left hd (by rw [neg_div]; linarith)
      · have hl : a/p ≤ -1 := by linarith [le_of_not_ge h]
        have ha₂ := (div_le_iff₀ hp).mp hl
        have hle : 1+a/z ≤ (z-p)/z := by
          rw [sub_div, div_self hz.ne']
          have hnum : a ≤ -p := by linarith
          have hq := div_le_div_of_nonneg_right hnum hz.le
          rw [neg_div] at hq
          linarith
        rw [max_eq_left (le_of_not_ge h), sub_zero]
        exact max_le hd hle

private theorem ahead_measurable_arg (p : ℝ) : Measurable (ahead p) := by
  unfold ahead
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    (by fun_prop) (by fun_prop)

theorem ahead_sub_integrable {p z : ℝ} (hp : 0 < p) (hz : 0 < z) (v : ℝ)
    {ρ : ℝ → ℝ} (hρ : Integrable ρ) (hρ₀ : ∀ q, 0 ≤ ρ q) :
    Integrable (fun q => (ahead p (v-q) - ahead z (v-q))*ρ q) := by
  have hf : Measurable (fun q => ahead p (v-q) - ahead z (v-q)) :=
    ((ahead_measurable_arg p).comp (by fun_prop)).sub ((ahead_measurable_arg z).comp (by fun_prop))
  refine (hρ.const_mul (2 * |Real.log (p/z)| + 1)).mono'
    (hf.aestronglyMeasurable.mul hρ.aestronglyMeasurable) (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ₀ q)]
  exact mul_le_mul_of_nonneg_right (aperture_ahead_sub_bound hp hz _) (hρ₀ q)

variable {F : Barrier} {E : Family F} {s : Schedule} {b : Travel E s}

theorem aperture_opticalShift_increment {e f v p z : ℝ} (he : 0 < e) (hm : 0 < e*(1-f))
    (hi : Integrable (lightSource b e f)) (hn : ∀ q, 0 ≤ lightSource b e f q)
    (hs : (∫ q, lightSource b e f q) ≤ e/(e*(1-f)) - 1/2)
    (hp : 0 < p) (hpz : p ≤ z) :
    opticalShift b e f v z - opticalShift b e f v p ∈
      Icc (Real.log (z/p)) ((2*e/(e*(1-f)) + ∫ q, lightSource b e f q) * Real.log (z/p)) := by
  let m := e*(1-f)
  let B := e^(5/2:ℝ)/m
  let ρ := lightSource b e f
  let S := ∫ q, ρ q
  let D := Real.log (z/p)
  have hz := hp.trans_le hpz
  have hB : 0 < B := div_pos (Real.rpow_pos_of_pos he _) hm
  have hD : 0 ≤ D := Real.log_nonneg ((one_le_div hp).mpr hpz)
  have h₁ := ahead_sub_integrable hz hB v hi hn
  have h₂ := ahead_sub_integrable hp hB v hi hn
  have h₃ := ahead_sub_integrable hz hp v hi hn
  have hI : (∫ q, (ahead z (v-q) - ahead B (v-q))*ρ q) -
      (∫ q, (ahead p (v-q) - ahead B (v-q))*ρ q) =
      ∫ q, (ahead z (v-q) - ahead p (v-q))*ρ q := by
    rw [← integral_sub h₁ h₂]
    exact integral_congr_ae (Eventually.of_forall fun q => by ring)
  have hlo : -2*D*S ≤ ∫ q, (ahead z (v-q) - ahead p (v-q))*ρ q := by
    rw [← integral_const_mul]
    exact integral_mono (hi.const_mul _) h₃ (fun q => mul_le_mul_of_nonneg_right
      (ahead_increment hp hpz _).1 (hn q))
  have hhi : (∫ q, (ahead z (v-q) - ahead p (v-q))*ρ q) ≤ D*S := by
    rw [← integral_const_mul]
    exact integral_mono h₃ (hi.const_mul _) (fun q => mul_le_mul_of_nonneg_right
      (ahead_increment hp hpz _).2 (hn q))
  have hlog : Real.log (z/B) - Real.log (p/B) = D := by
    rw [Real.log_div hz.ne' hB.ne', Real.log_div hp.ne' hB.ne', show D = Real.log (z/p) from rfl,
      Real.log_div hz.ne' hp.ne']
    ring
  have hshift : opticalShift b e f v z - opticalShift b e f v p =
      (2*e/m)*D + ∫ q, (ahead z (v-q) - ahead p (v-q))*ρ q := by
    change (2*e/m)*Real.log (z/B) + _ - ((2*e/m)*Real.log (p/B) + _) = _
    rw [← hI, ← hlog]
    ring
  rw [hshift]
  change _ ∈ Icc D ((2*e/m + S)*D)
  have hs' : S ≤ e/m - 1/2 := hs
  have hmass := mul_le_mul_of_nonneg_right hs' hD
  constructor
  · change D ≤ _
    rw [mul_div_assoc]
    linarith only [hlo, hmass]
  · change _ ≤ (2*e/m + S)*D
    linarith only [hhi]

theorem aperture_opticalShift_reference {e f v : ℝ} (he : 0 < e) (hm : 0 < e*(1-f)) :
    opticalShift b e f v (e^(5/2:ℝ)/(e*(1-f))) = 0 := by
  have hB : 0 < e^(5/2:ℝ)/(e*(1-f)) := div_pos (Real.rpow_pos_of_pos he _) hm
  simp only [opticalShift, div_self hB.ne', Real.log_one, mul_zero, sub_self, zero_mul, zero_add, integral_zero]

theorem aperture_opticalShift_increasing {e f v : ℝ} (he : 0 < e) (hm : 0 < e*(1-f))
    (hi : Integrable (lightSource b e f)) (hn : ∀ q, 0 ≤ lightSource b e f q)
    (hs : (∫ q, lightSource b e f q) ≤ e/(e*(1-f)) - 1/2) :
    StrictMonoOn (opticalShift b e f v) (Ioi 0) := by
  intro p hp z _ hpz
  have h := (aperture_opticalShift_increment (v := v) he hm hi hn hs (mem_Ioi.mp hp) hpz.le).1
  have hlog : 0 < Real.log (z/p) := Real.log_pos ((one_lt_div (mem_Ioi.mp hp)).mpr hpz)
  exact sub_pos.mp (hlog.trans_le h)

theorem aperture_opticalShift_continuousOn {e f v : ℝ} (he : 0 < e) (hm : 0 < e*(1-f))
    (hi : Integrable (lightSource b e f)) (hn : ∀ q, 0 ≤ lightSource b e f q)
    (hs : (∫ q, lightSource b e f q) ≤ e/(e*(1-f)) - 1/2) :
    ContinuousOn (opticalShift b e f v) (Ioi 0) := by
  let A := fun u : ℝ => opticalShift b e f v (Real.exp u)
  let C := 2*e/(e*(1-f)) + ∫ q, lightSource b e f q
  have hC : 0 ≤ C :=
    add_nonneg (div_nonneg (mul_nonneg (by norm_num) he.le) hm.le) (integral_nonneg hn)
  have hinc {x y : ℝ} (hxy : x ≤ y) : A y - A x ∈ Icc (y-x) (C*(y-x)) := by
    have h := aperture_opticalShift_increment (b := b) (v := v) he hm hi hn hs
      (Real.exp_pos x) (Real.exp_le_exp.mpr hxy)
    rw [Real.log_div (Real.exp_ne_zero y) (Real.exp_ne_zero x), Real.log_exp, Real.log_exp] at h
    exact h
  have hordered {x y : ℝ} (hxy : x ≤ y) : dist (A x) (A y) ≤ C * dist x y := by
    obtain ⟨hlo, hhi⟩ := hinc hxy
    have ha : A x ≤ A y := sub_nonneg.mp ((sub_nonneg.mpr hxy).trans hlo)
    rw [dist_comm (A x) (A y), dist_comm x y, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr ha), abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hhi
  have hA : LipschitzWith (Real.nnabs C) A := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [Real.coe_nnabs, abs_of_nonneg hC]
    rcases le_total x y with hxy | hyx
    · exact hordered hxy
    · simpa only [dist_comm (A x), dist_comm x] using hordered hyx
  have hlog : ContinuousOn Real.log (Ioi 0) :=
    Real.continuousOn_log.mono (fun _ hx => (mem_Ioi.mp hx).ne')
  refine ((hA.continuous : Continuous A).comp_continuousOn hlog).congr (fun p hp => ?_)
  change opticalShift b e f v p = opticalShift b e f v (Real.exp (Real.log p))
  rw [Real.exp_log (mem_Ioi.mp hp)]

end QG.Scalar.Barriers
