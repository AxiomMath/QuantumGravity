import QG.Approximation.Symbols.Radial

/-! A smooth profile. The radial coordinate interpolates between −exp(1/(r−1)) at the inner
edge and log r on the exterior. Time translation in this coordinate has a smooth stationary
extension. -/

noncomputable section
open Set Real Filter
open scoped ContDiff Topology
namespace QG.Approximation.Radial

def mix (r : ℝ) := smoothTransition (2*r-3)

theorem mix_near {r : ℝ} (hr : r ≤ 3/2) : mix r = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem mix_far {r : ℝ} (hr : 2 ≤ r) : mix r = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem mix_contDiff : ContDiff ℝ ∞ mix :=
  smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun r : ℝ => 2*r-3))

theorem mix_mono : Monotone mix :=
  smoothTransition.monotone.comp (show Monotone (fun r : ℝ => 2*r-3) by
    intro x y h; dsimp; linarith)

def coordinate (r : ℝ) : ℝ :=
  mix r * log r - (1 - mix r) * exp (r-1)⁻¹

theorem near {r : ℝ} (hr : r ≤ 3/2) : coordinate r = -exp (r-1)⁻¹ := by
  simp [coordinate, mix_near hr]

theorem far {r : ℝ} (hr : 2 ≤ r) : coordinate r = log r := by
  simp [coordinate, mix_far hr]

variable {r : ℝ}

theorem smoothAt (hr : 1 < r) : ContDiffAt ℝ ∞ coordinate r := by
  have hr' : r ≠ 0 := by linarith
  have hr'' : r - 1 ≠ 0 := by linarith
  exact (mix_contDiff.contDiffAt.mul (contDiffAt_id.log hr')).sub
    ((contDiffAt_const.sub mix_contDiff.contDiffAt).mul
      ((contDiffAt_id.sub contDiffAt_const).inv hr'').exp)

theorem derivative (hr : 1 < r) :
    deriv coordinate r = mix r * r⁻¹ +
      (1 - mix r) * (exp (r-1)⁻¹ / (r-1)^2) +
      deriv mix r * (log r + exp (r-1)⁻¹) := by
  have hm := (mix_contDiff.differentiable (by simp) r).hasDerivAt
  have he := (((hasDerivAt_id' r).sub_const 1).inv
    (by dsimp; linarith : r-1 ≠ 0)).exp
  have h := ((hm.mul (Real.hasDerivAt_log (by linarith : r ≠ 0))).sub
    ((hm.const_sub 1).mul he)).deriv
  refine h.trans ?_
  simp only [Pi.inv_apply]
  ring

theorem pos (hr : 1 < r) : 0 < deriv coordinate r := by
  have hm : 0 ≤ mix r := smoothTransition.nonneg _
  have hm' : mix r ≤ 1 := smoothTransition.le_one _
  have hx : 0 < r := zero_lt_one.trans hr
  have hy : 0 < r-1 := sub_pos.mpr hr
  rw [derivative hr]
  apply add_pos_of_pos_of_nonneg _ (mul_nonneg mix_mono.deriv_nonneg
    (add_nonneg (log_pos hr).le (exp_pos _).le))
  rcases hm.eq_or_lt with e|h
  · rw [← e, zero_mul, zero_add, sub_zero, one_mul]
    positivity
  exact add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (sub_nonneg.mpr hm') (by positivity))

theorem continuousOn : ContinuousOn coordinate (Ioi 1) :=
  fun _ hr => (smoothAt hr).continuousAt.continuousWithinAt

theorem strict : StrictMonoOn coordinate (Ioi 1) :=
  strictMonoOn_of_deriv_pos (convex_Ioi _) continuousOn fun _ h => pos (interior_subset h)

theorem full (y : ℝ) : ∃ r, 1 < r ∧ coordinate r = y := by
  let a := 1 + (|y| + 4)⁻¹
  let b := 2 + exp y
  have ha : 1 < a := lt_add_of_pos_right _ (by positivity)
  have ha' : a ≤ 3/2 := by
    have h : (|y| + 4)⁻¹ ≤ 2⁻¹ := (inv_le_inv₀ (by positivity) (by norm_num)).mpr
      (by linarith [abs_nonneg y])
    unfold a
    linarith
  have hb : 2 ≤ b := le_add_of_nonneg_right (exp_pos _).le
  have hlo : coordinate a ≤ y := by
    rw [near ha', show a - 1 = (|y|+4)⁻¹ by dsimp [a]; ring, inv_inv]
    linarith [add_one_le_exp (|y|+4), neg_le_abs y]
  have hhi : y ≤ coordinate b := by
    rw [far hb, ← log_exp y]
    exact log_le_log (exp_pos _) (le_add_of_nonneg_left (by norm_num))
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (show a ≤ b by linarith)
    (continuousOn.mono (fun _ h => ha.trans_le h.1)) (show y ∈ Icc _ _ from ⟨hlo,hhi⟩)
  exact ⟨r, ha.trans_le hr.1, he⟩

def radius (y : ℝ) := (full y).choose

theorem radius_gt (y : ℝ) : 1 < radius y := (full y).choose_spec.1

@[simp] theorem coordinate_radius (y : ℝ) : coordinate (radius y) = y := (full y).choose_spec.2

theorem radius_coordinate (hr : 1 < r) : radius (coordinate r) = r :=
  strict.injOn (radius_gt _) hr (coordinate_radius _)

theorem smoothRadius : ContDiff ℝ ∞ radius := by
  rw [contDiff_iff_contDiffAt]
  intro y
  have hs := smoothAt (radius_gt y)
  have hd := (hs.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv
    (pos (radius_gt y)).ne'
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let f := hs.localInverse hd hn
  have hi : ContDiffAt ℝ ∞ f y := by
    have h := hs.to_localInverse hd hn
    rwa [coordinate_radius] at h
  have he : f y = radius y := by
    have h := hs.localInverse_apply_image hd hn
    rwa [coordinate_radius] at h
  have hr : ∀ᶠ z in 𝓝 y, coordinate (f z) = z := by
    have h := (hs.hasStrictFDerivAt' hd hn).eventually_right_inverse
    rwa [coordinate_radius] at h
  refine hi.congr_of_eventuallyEq ?_
  have hu : 1 < f y := he.symm ▸ radius_gt _
  filter_upwards [hr, hi.continuousAt.eventually (lt_mem_nhds hu)] with z hz hz'
  exact strict.injOn (radius_gt _) hz' ((coordinate_radius _).trans hz.symm)

theorem radius_derivative (y : ℝ) :
    HasDerivAt radius (deriv coordinate (radius y))⁻¹ y :=
  HasDerivAt.of_local_left_inverse smoothRadius.continuous.continuousAt
    ((smoothAt (radius_gt y)).differentiableAt (by simp)).hasDerivAt (pos (radius_gt y)).ne'
    (.of_forall coordinate_radius)

end QG.Approximation.Radial
