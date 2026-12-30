import QG.Scalar.Scattering.Radial.RadialMovingFourier

/-! Local comparison with a plane wave on the central part of a folded
principal value. The physical length of the interval, rather than a lower
bound on the width, determines the error. -/

noncomputable section
open Filter MeasureTheory Set
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

open private phaseProduct from QG.Scalar.Scattering.Radial.RadialNonstationary

private theorem late_cis_sub_le (u v : ℝ) : ‖cis u - cis v‖ ≤ |u - v| := by
  have h : cis (u-v) * cis v = cis u := by rw [← phaseProduct, sub_add_cancel]
  rw [← Real.norm_eq_abs]
  calc
    _ = ‖(cis (u-v) - 1) * cis v‖ := by rw [sub_mul, one_mul, h]
    _ = ‖cis (u-v) - 1‖ := by rw [norm_mul, show ‖cis v‖ = 1 from
      Complex.norm_exp_I_mul_ofReal _, mul_one]
    _ ≤ _ := Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem late_radial_taylor {x y L : ℝ} {φ : ℝ → ℝ}
    (hL : 0 ≤ L) (hφ : ContDiff ℝ 2 φ) (hy : y ∈ Icc (x-1) (x+1))
    (hd : ∀ z ∈ Icc (x-1) (x+1), |deriv (deriv φ) z| ≤ L) :
    |φ y - (φ x + deriv φ x * (y-x))| ≤ L * |y-x|^2 := by
  have hx : x ∈ Icc (x-1) (x+1) := ⟨by linarith,by linarith⟩
  have hu (z : ℝ) (hz : z ∈ uIcc x y) : z ∈ Icc (x-1) (x+1) :=
    ⟨le_trans (le_min hx.1 hy.1) hz.1,le_trans hz.2 (max_le hx.2 hy.2)⟩
  have hder : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have hdiff (z : ℝ) (hz : z ∈ uIcc x y) : ‖deriv φ z - deriv φ x‖ ≤ L * |y-x| := by
    have hd' (z : ℝ) (hz : z ∈ uIcc x y) : ‖deriv (deriv φ) z‖ ≤ L := by
      rw [Real.norm_eq_abs]
      exact hd z (hu z hz)
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (hder.differentiable (by decide) z).hasDerivAt.hasDerivWithinAt) hd'
      (convex_uIcc x y) left_mem_uIcc hz
    rw [Real.norm_eq_abs (z-x)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc hz) hL)
  let g (z : ℝ) := φ z - deriv φ x * (z-x)
  have hg (z : ℝ) : HasDerivAt g (deriv φ z - deriv φ x) z := by
    simpa only [g, Pi.sub_def, mul_one] using
      (hφ.differentiable (by norm_num) z).hasDerivAt.sub
        (((hasDerivAt_id' z).sub_const x).const_mul (deriv φ x))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hg z).hasDerivWithinAt) hdiff (convex_uIcc x y) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  simpa only [g, sub_self, mul_zero, sub_zero, sub_sub, add_comm (deriv φ x * (y-x)),
    pow_two, mul_assoc] using h

private theorem late_wave_taylor {x y M L t : ℝ} {f : ℝ → ℂ} {φ : ℝ → ℝ}
    (hL : 0 ≤ L) (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 2 φ)
    (hy : y ∈ Icc (x-1) (x+1))
    (hb : ∀ z ∈ Icc (x-1) (x+1), ‖f z‖ ≤ M ∧ ‖deriv f z‖ ≤ M ∧
      1 ≤ L * |deriv φ z| ∧ |deriv (deriv φ) z| ≤ L) :
    ‖cis (t * φ y) * f y - cis (t * (φ x + deriv φ x * (y-x))) * f x‖ ≤
      M * |y-x| + |t| * (L * |y-x|^2) * M := by
  have hx : x ∈ Icc (x-1) (x+1) := ⟨by linarith, by linarith⟩
  have hdiff := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hf.differentiable (by decide) z).hasDerivAt.hasDerivWithinAt)
    (fun z hz => (hb z hz).2.1) (convex_Icc (x-1) (x+1)) hx hy
  rw [Real.norm_eq_abs (y-x)] at hdiff
  have he := late_cis_sub_le (t * φ y) (t * (φ x + deriv φ x * (y-x)))
  rw [← mul_sub,abs_mul] at he
  have hphase := he.trans (mul_le_mul_of_nonneg_left
    (late_radial_taylor hL hφ hy (fun z hz => (hb z hz).2.2.2)) (abs_nonneg _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cis (t * φ y) * f x) _).trans ?_
  rw [← mul_sub, ← sub_mul, norm_mul, norm_mul,
    show ‖cis (t * φ y)‖ = 1 from Complex.norm_exp_I_mul_ofReal _, one_mul]
  exact add_le_add hdiff (mul_le_mul hphase (hb x hx).1 (norm_nonneg _) (by positivity))

/-- Subtract on one arm before integrating at zero. The estimate holds
also when the entire width lies inside the central interval. -/
theorem late_radial_center (ϑ : Cutoff) {x δ M L K h t N : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hM : 0 ≤ M) (hL : 1 ≤ L) (hK : 0 ≤ K)
    (hh : |h| ≤ 1) (hN : 1 ≤ N) (ht : N^3 ≤ |t|) (hn : |t| * |h| * δ ≤ N)
    {f : ℝ → ℂ} {φ : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 2 φ)
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, |ϑ.value r| ≤ K ∧ |deriv ϑ.value r| ≤ K)
    (hb : ∀ y ∈ Icc (x-1) (x+1), ‖f y‖ ≤ M ∧ ‖deriv f y‖ ≤ M ∧
      1 ≤ L * |deriv φ y| ∧ |deriv (deriv φ) y| ≤ L) :
    let G := fun r : ℝ => (ϑ.value r / (Real.pi * r) : ℝ) •
      (cis (t * φ (x + h*r)) * f (x + h*r) -
       cis (t * (φ x + deriv φ x * (x + h*r - x))) * f x)
    IntervalIntegrable G volume 0 δ ∧
      ‖∫ r in (0 : ℝ)..δ, G r‖ ≤ K * M * (1+L) / N := by
  intro G
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  let C := K * M * (|h| + |t| * L * |h|^2 * δ)
  have hG (r : ℝ) (hr : r ∈ Ioc 0 δ) : ‖G r‖ ≤ C := by
    have hr₀ := hr.1
    have hr₁ := hr.2.trans hδ₁
    have hhr : |h*r| ≤ 1 := by
      rw [abs_mul, abs_of_pos hr₀]
      exact (mul_le_of_le_one_left hr₀.le hh).trans hr₁
    have hy : x + h*r ∈ Icc (x-1) (x+1) := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp hhr
      exact ⟨by linarith,by linarith⟩
    have h₁ := late_wave_taylor (t := t) hL₀ hf hφ hy hb
    have h₂ : |ϑ.value r / (Real.pi * r)| ≤ K / r := by
      rw [abs_div,abs_of_pos (mul_pos Real.pi_pos hr₀)]
      exact (div_le_div_of_nonneg_right (hc r ⟨hr₀.le,hr₁⟩).1 (by positivity [Real.pi_pos])).trans
        (div_le_div_of_nonneg_left hK hr₀ (le_mul_of_one_le_left hr₀.le
          (by linarith [Real.pi_gt_three])))
    dsimp only [G]
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul h₂ h₁ (norm_nonneg _) (by positivity)).trans ?_
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hr₀]
    calc
      _ = K * M * (|h| + |t| * L * |h|^2 * r) := by field_simp
      _ ≤ C := by unfold C; gcongr; exact hr.2
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le]
    have hm : Measurable G := by
      have hf' := hf.continuous.measurable
      have hφ' := hφ.continuous.measurable
      have hc' := (ϑ.smooth 0).continuous.measurable
      unfold G cis
      fun_prop
    exact (integrableOn_const (measure_Ioc_lt_top (a := (0 : ℝ)) (b := δ)).ne
      (C := C)).mono' hm.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc hG)
  · have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := G) (a := 0) (b := δ) (C := C)
      (fun r hr => hG r (by rwa [uIoc_of_le hδ.le] at hr))
    rw [sub_zero,abs_of_pos hδ] at hnorm
    have hN₀ : 0 < N := one_pos.trans_le hN
    have ht₀ : 0 < |t| := (pow_pos hN₀ _).trans_le ht
    have hlen : (|h| + |t| * L * |h|^2 * δ) * δ ≤ (1+L)/N := by
      apply (mul_le_mul_iff_right₀ ht₀).mp
      calc
        _ = |t| * |h| * δ + L * (|t| * |h| * δ)^2 := by ring
        _ ≤ N + L * N^2 := by gcongr
        _ ≤ N^3 * ((1+L)/N) := by
          rw [show N^3 * ((1+L)/N) = N^2 + L * N^2 by field_simp]
          gcongr
          exact le_self_pow₀ hN (by decide)
        _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)
    refine hnorm.trans ?_
    rw [show C*δ = K*M*((|h| + |t| * L * |h|^2 * δ) * δ) by unfold C; ring,
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hlen (by positivity)

end QG.Scalar.Scattering
