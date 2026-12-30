import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinPositionProduct

/-! Scaled finite-difference bounds for a position multiplier. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Scattering QG.Geometry
open private positionDifference positionDifference_ae from
  QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinPositionDifference
open private scalarProduct_memLp scalarProduct_norm from
  QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinPositionProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

private abbrev V := PiLp 2 (fun _ : Component => ℂ)
private abbrev Wave := Lp V 2 (volume : Measure Space3)

private theorem scaled_multiplier_difference {f : Space3 → ℝ} {S B : ℝ}
    (h₁ : Differentiable ℝ f) (h₂ : Differentiable ℝ (fderiv ℝ f))
    (hf : ∀ b, ‖fderiv ℝ f b‖ ≤ B * S ∧ ‖fderiv ℝ (fderiv ℝ f) b‖ ≤ B * S ^ 2)
    (s b : Space3) :
    |f (b+s) - f b| ≤ (B * S) * ‖s‖ ∧
      |(f (b+s+s) - f (b+s)) - (f (b+s) - f b)| ≤ (B * S ^ 2) * ‖s‖ ^ 2 := by
  have hDiff (x y : Space3) : ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ (B * S ^ 2) * ‖y-x‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun t _ => h₂ t)
      (fun t _ => (hf t).2) (Set.mem_univ x) (Set.mem_univ y)
  have hFirst : ‖f (b+s) - f b‖ ≤ (B * S) * ‖(b+s)-b‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun t _ => h₁ t)
      (fun t _ => (hf t).1) (Set.mem_univ b) (Set.mem_univ (b+s))
  refine ⟨by simpa only [Real.norm_eq_abs, add_sub_cancel_left] using hFirst, ?_⟩
  let g (x : Space3) := f (x+s) - f x
  have hDeriv (x : Space3) : HasFDerivAt g (fderiv ℝ f (x+s) - fderiv ℝ f x) x := by
    have hshift := (h₁ (x+s)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const s)
    change HasFDerivAt ((fun t => f (t+s)) - f) _ _
    simpa only [id_eq, Function.comp_def, ContinuousLinearMap.comp_id] using
      hshift.sub (h₁ x).hasFDerivAt
  have hg : ‖g (b+s) - g b‖ ≤ ((B * S ^ 2) * ‖s‖) * ‖(b+s)-b‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun t _ => (hDeriv t).differentiableAt)
      (fun t _ => by
        rw [(hDeriv t).fderiv]
        simpa only [add_sub_cancel_left] using hDiff t (t+s))
      (Set.mem_univ b) (Set.mem_univ (b+s))
  simpa only [g, Real.norm_eq_abs, add_sub_cancel_left, pow_two, mul_assoc] using hg

private theorem scaled_multiply_ae {f : Space3 → ℝ} {B : ℝ} (hm : Measurable f)
    (hf : ∀ b, |f b| ≤ B) (u : Wave) :
    ⇑(trialEinsteinCenterMultiply f u) =ᵐ[volume] fun b => (f b : ℂ) • u b := by
  have hEq (b : Space3) : f b • u b = (f b : ℂ) • u b :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  have hReal : MemLp (fun b => f b • u b) 2 volume := by
    simpa only [hEq] using scalarProduct_memLp hm hf u
  rw [trialEinsteinCenterMultiply, dite_eq_left hReal]
  exact hReal.coeFn_toLp.mono (fun b hb => hb.trans (hEq b))

private theorem scaled_second_difference {f : Space3 → ℝ} {S B : ℝ}
    (h₁ : Differentiable ℝ f) (h₂ : Differentiable ℝ (fderiv ℝ f))
    (hf : ∀ b, |f b| ≤ B ∧ ‖fderiv ℝ f b‖ ≤ B * S ∧ ‖fderiv ℝ (fderiv ℝ f) b‖ ≤ B * S ^ 2)
    (i : Axis) {h : ℝ} (hh : h ≠ 0) (u : Wave) :
    ‖positionDifference i h (positionDifference i h (trialEinsteinCenterMultiply f u))‖ ≤
      B * ‖positionDifference i h (positionDifference i h u)‖ +
        2 * (B * S) * ‖positionDifference i h u‖ + (B * S ^ 2) * ‖u‖ := by
  let s : Space3 := h • axis i
  let q := trialEinsteinCenterMultiply f u
  let D := positionDifference i h
  let c : ℂ := (h : ℂ)⁻¹
  have hs : ‖s‖ = |h| := by
    dsimp [s]
    rw [norm_smul, Real.norm_eq_abs, show ‖axis i‖ = 1 by simp [axis], mul_one]
  let f₀ (b : Space3) := f (b+s+s)
  let f₁ (b : Space3) := h⁻¹ * (f (b+s+s) - f (b+s))
  let f₂ (b : Space3) := h⁻¹ ^ 2 * ((f (b+s+s) - f (b+s)) - (f (b+s) - f b))
  have hc := h₁.continuous
  have h₀ (b : Space3) : |f₀ b| ≤ B := (hf _).1
  have hF₁ (b : Space3) : |f₁ b| ≤ B * S := by
    have hb := (scaled_multiplier_difference h₁ h₂ (fun b => (hf b).2) s (b+s)).1
    rw [hs] at hb
    change |h⁻¹ * (f (b+s+s) - f (b+s))| ≤ B * S
    rw [abs_mul, abs_inv]
    exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (abs_nonneg h))).trans_eq (by
      rw [mul_left_comm, inv_mul_cancel₀ (abs_ne_zero.mpr hh), mul_one])
  have hF₂ (b : Space3) : |f₂ b| ≤ B * S ^ 2 := by
    have hb := (scaled_multiplier_difference h₁ h₂ (fun b => (hf b).2) s b).2
    rw [hs] at hb
    change |h⁻¹ ^ 2 * ((f (b+s+s) - f (b+s)) - (f (b+s) - f b))| ≤ B * S ^ 2
    rw [abs_mul, ← pow_abs, abs_inv]
    exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq (by
      rw [mul_left_comm, ← mul_pow, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_pow, mul_one])
  have m₀ : Measurable f₀ := hc.measurable.comp ((measurable_id.add_const s).add_const s)
  have m₁ : Measurable f₁ :=
    measurable_const.mul (m₀.sub (hc.measurable.comp (measurable_id.add_const s)))
  have m₂ : Measurable f₂ := measurable_const.mul
    ((m₀.sub (hc.measurable.comp (measurable_id.add_const s))).sub
      ((hc.measurable.comp (measurable_id.add_const s)).sub hc.measurable))
  let p₀ := (scalarProduct_memLp m₀ h₀ (D (D u))).toLp _
  let p₁ := (scalarProduct_memLp m₁ hF₁ (D u)).toLp _
  let p₂ := (scalarProduct_memLp m₂ hF₂ u).toLp _
  have r₀ : ⇑p₀ =ᵐ[volume] fun b => (f₀ b : ℂ) • D (D u) b :=
    (scalarProduct_memLp m₀ h₀ (D (D u))).coeFn_toLp
  have r₁ : ⇑p₁ =ᵐ[volume] fun b => (f₁ b : ℂ) • D u b :=
    (scalarProduct_memLp m₁ hF₁ (D u)).coeFn_toLp
  have r₂ : ⇑p₂ =ᵐ[volume] fun b => (f₂ b : ℂ) • u b :=
    (scalarProduct_memLp m₂ hF₂ u).coeFn_toLp
  have hShift := (measurePreserving_add_right (volume : Measure Space3) s).quasiMeasurePreserving
  have hq := scaled_multiply_ae hc.measurable (fun b => (hf b).1) u
  have hD (w : Wave) : ⇑(D w) =ᵐ[volume] fun b => c • (w (b+s) - w b) :=
    positionDifference_ae i h w
  have he : D (D q) = p₀ + (2 : ℂ) • p₁ + p₂ := by
    apply Lp.ext
    filter_upwards [hD (D q), hD q, hShift.ae (hD q), hD (D u), hD u, hShift.ae (hD u),
      hq, hShift.ae hq, hShift.ae (hShift.ae hq), r₀, r₁, r₂,
      Lp.coeFn_add (p₀ + (2 : ℂ) • p₁) p₂, Lp.coeFn_add p₀ ((2 : ℂ) • p₁),
      Lp.coeFn_smul (2 : ℂ) p₁]
      with b hddq hdq hdq' hddu hdu hdu' hq₀ hq₁ hq₂ hp₀ hp₁ hp₂ ha₂ ha₁ hm
    change D q (b+s) = c • (q (b+s+s) - q (b+s)) at hdq'
    change D u (b+s) = c • (u (b+s+s) - u (b+s)) at hdu'
    change q (b+s) = (f (b+s) : ℂ) • u (b+s) at hq₁
    change q (b+s+s) = (f (b+s+s) : ℂ) • u (b+s+s) at hq₂
    rw [hddq, hdq', hdq, hq₂, hq₁, hq₀, ha₂, Pi.add_apply, ha₁, Pi.add_apply, hm,
      Pi.smul_apply, hp₀, hp₁, hp₂, hddu, hdu', hdu]
    simp only [f₀, f₁, f₂, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sub,
      Complex.ofReal_pow, c]
    module
  change ‖D (D q)‖ ≤ B * ‖D (D u)‖ + 2 * (B * S) * ‖D u‖ + (B * S ^ 2) * ‖u‖
  rw [he]
  calc
    _ ≤ ‖p₀ + (2 : ℂ) • p₁‖ + ‖p₂‖ := norm_add_le _ _
    _ ≤ (‖p₀‖ + ‖(2 : ℂ) • p₁‖) + ‖p₂‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = ‖p₀‖ + 2 * ‖p₁‖ + ‖p₂‖ := by
      rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    _ ≤ B * ‖D (D u)‖ + 2 * ((B * S) * ‖D u‖) + (B * S ^ 2) * ‖u‖ :=
      add_le_add (add_le_add (scalarProduct_norm h₀ r₀)
        (mul_le_mul_of_nonneg_left (scalarProduct_norm hF₁ r₁) (by norm_num)))
        (scalarProduct_norm hF₂ r₂)
    _ = _ := by rw [mul_assoc 2]

end QG.Scalar.Laboratory
