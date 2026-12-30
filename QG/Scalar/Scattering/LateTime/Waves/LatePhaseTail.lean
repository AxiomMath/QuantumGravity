import QG.Scalar.Scattering.Shifts.HardShiftIncomingDerivative

/-! An inverse-frequency bound with both endpoints retained. -/

noncomputable section
open MeasureTheory Set
namespace QG.Scalar.Scattering
open ScalarModel

open private hasDerivAt_cis_radial from QG.Scalar.Scattering.Radial.RadialNonstationary

private theorem latePhaseTail_invSquare_continuous {δ : ℝ} (hδ : 0 < δ) :
    ContinuousOn (fun x : ℝ => (x^2)⁻¹) (Icc δ 1) := by
  refine (continuous_id.continuousOn.pow 2).inv₀ fun x hx => ?_
  exact pow_ne_zero 2 (hδ.trans_le hx.1).ne'

private theorem latePhaseTail_invSquare_integral {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    (∫ x in δ..1, (x^2)⁻¹) ≤ δ⁻¹ := by
  have hDeriv (x : ℝ) (hx : x ∈ uIcc δ 1) : HasDerivAt (fun y : ℝ => -(y⁻¹)) ((x^2)⁻¹) x := by
    rw [uIcc_of_le hδ₁] at hx
    exact ((hasDerivAt_inv (hδ.trans_le hx.1).ne').neg).congr_deriv (by simp only [neg_neg])
  have hc : ContinuousOn (fun x : ℝ => (x^2)⁻¹) (uIcc δ 1) := by
    rw [uIcc_of_le hδ₁]
    exact latePhaseTail_invSquare_continuous hδ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv hc.intervalIntegrable, inv_one]
  linarith

set_option maxHeartbeats 650000 in
theorem late_phase_tail {δ M L t : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hM : 0 ≤ M) (hL : 1 ≤ L) (ht : t ≠ 0)
    {f df : ℝ → ℂ} {φ ψ ω : ℝ → ℝ}
    (hf : ∀ x ∈ Icc δ 1, HasDerivAt f (df x) x)
    (hφ : ∀ x ∈ Icc δ 1, HasDerivAt φ (ψ x) x)
    (hψ : ∀ x ∈ Icc δ 1, HasDerivAt ψ (ω x) x)
    (hdf : ContinuousOn df (Icc δ 1)) (hω : ContinuousOn ω (Icc δ 1))
    (hbound : ∀ x ∈ Icc δ 1, ‖f x‖ ≤ M/x ∧ ‖df x‖ ≤ M/x^2 ∧
      1 ≤ L * |ψ x| ∧ |ω x| ≤ L) :
    ‖∫ x in δ..1, cis (t * φ x) * f x‖ ≤ 4 * M * L^3 / (|t| * δ) := by
  let C : ℂ := Complex.I * (t : ℂ)
  let E (x : ℝ) := cis (t * φ x)
  let dE (x : ℝ) := E x * (C * (ψ x : ℂ))
  let g (x : ℝ) := f x / (ψ x : ℂ)
  let dg (x : ℝ) := (df x * (ψ x : ℂ) - f x * (ω x : ℂ)) / (ψ x : ℂ)^2
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hL₃ : L ≤ L^3 := by
    calc
      L = L * 1 := (mul_one _).symm
      _ ≤ L * L^2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL) hL₀
      _ = L^3 := by ring
  have hψNe (x : ℝ) (hx : x ∈ Icc δ 1) : ψ x ≠ 0 := by
    intro h
    have hb := (hbound x hx).2.2.1
    simp only [h, abs_zero, mul_zero] at hb
    linarith
  have hψC (x : ℝ) (hx : x ∈ Icc δ 1) : (ψ x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hψNe x hx)
  have hInv (x : ℝ) (hx : x ∈ Icc δ 1) : |ψ x|⁻¹ ≤ L := by
    rw [inv_eq_one_div, div_le_iff₀ (abs_pos.mpr (hψNe x hx))]
    exact (hbound x hx).2.2.1
  have hE (x : ℝ) (hx : x ∈ Icc δ 1) : HasDerivAt E (dE x) x := by
    have h := hasDerivAt_cis_radial ((hφ x hx).const_mul t)
    simpa only [E, dE, C, Complex.ofReal_mul, mul_assoc] using h
  have hg (x : ℝ) (hx : x ∈ Icc δ 1) : HasDerivAt g (dg x) x := by
    exact (hf x hx).div (hψ x hx).ofReal_comp (hψC x hx)
  have hcE : ContinuousOn E (Icc δ 1) := fun x hx => (hE x hx).continuousAt.continuousWithinAt
  have hcg : ContinuousOn g (Icc δ 1) := fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hcf : ContinuousOn f (Icc δ 1) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hcψ : ContinuousOn (fun x => (ψ x : ℂ)) (Icc δ 1) :=
    Complex.continuous_ofReal.comp_continuousOn fun x hx => (hψ x hx).continuousAt.continuousWithinAt
  have hcω : ContinuousOn (fun x => (ω x : ℂ)) (Icc δ 1) :=
    Complex.continuous_ofReal.comp_continuousOn hω
  have hcdg : ContinuousOn dg (Icc δ 1) :=
    ((hdf.mul hcψ).sub (hcf.mul hcω)).div (hcψ.pow 2) fun x hx => pow_ne_zero 2 (hψC x hx)
  have hcdE : ContinuousOn dE (Icc δ 1) := hcE.mul (continuousOn_const.mul hcψ)
  have hInterior {x : ℝ} (hx : x ∈ Ioo (min δ 1) (max δ 1)) : x ∈ Icc δ 1 :=
    Ioo_subset_Icc_self (by simpa only [min_eq_left hδ₁, max_eq_right hδ₁] using hx)
  have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := δ) (b := 1)
    (by simpa only [uIcc_of_le hδ₁] using hcg)
    (by simpa only [uIcc_of_le hδ₁] using hcE)
    (fun x hx => hg x (hInterior hx))
    (fun x hx => hE x (hInterior hx))
    ((show ContinuousOn dg (uIcc δ 1) by simpa only [uIcc_of_le hδ₁] using hcdg).intervalIntegrable)
    ((show ContinuousOn dE (uIcc δ 1) by simpa only [uIcc_of_le hδ₁] using hcdE).intervalIntegrable)
  have hProduct : (∫ x in δ..1, g x * dE x) = C * (∫ x in δ..1, E x * f x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hδ₁] at hx
    dsimp only [g, dE]
    field_simp [hψC x hx]
  rw [hProduct] at hParts
  have hEnorm (x : ℝ) : ‖E x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hgBound (x : ℝ) (hx : x ∈ Icc δ 1) : ‖g x‖ ≤ M * L^3 / δ := by
    have hfx : ‖f x‖ ≤ M / δ :=
      (hbound x hx).1.trans (div_le_div_of_nonneg_left hM hδ hx.1)
    change ‖f x / (ψ x : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
    calc
      _ ≤ (M / δ) * L := mul_le_mul hfx (hInv x hx) (inv_nonneg.mpr (abs_nonneg _))
        (div_nonneg hM hδ.le)
      _ ≤ (M / δ) * L^3 := mul_le_mul_of_nonneg_left hL₃ (div_nonneg hM hδ.le)
      _ = _ := by ring
  have hdgBound (x : ℝ) (hx : x ∈ Icc δ 1) : ‖dg x‖ ≤ 2 * M * L^3 / x^2 := by
    obtain ⟨hfx, hdfx, _, hωx⟩ := hbound x hx
    have hx₀ : 0 < x := hδ.trans_le hx.1
    have hxSq : x^2 ≤ x := by nlinarith [mul_nonneg hx₀.le (sub_nonneg.mpr hx.2)]
    have hfx' := hfx.trans (div_le_div_of_nonneg_left hM (sq_pos_of_pos hx₀) hxSq)
    have hInv₀ : 0 ≤ |ψ x|⁻¹ := inv_nonneg.mpr (abs_nonneg _)
    have hInvSq := pow_le_pow_left₀ hInv₀ (hInv x hx) 2
    have hg' : dg x = df x / (ψ x : ℂ) - f x * (ω x : ℂ) / (ψ x : ℂ)^2 := by
      dsimp only [dg]
      field_simp [hψC x hx]
    rw [hg']
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    simp only [div_eq_mul_inv, ← inv_pow]
    have hMx : 0 ≤ M/x^2 := div_nonneg hM (sq_nonneg _)
    calc
      _ ≤ (M/x^2) * L + ((M/x^2) * L) * L^2 := by
        refine add_le_add (mul_le_mul hdfx (hInv x hx) hInv₀ hMx) ?_
        exact mul_le_mul (mul_le_mul hfx' hωx (abs_nonneg _) hMx)
          hInvSq (sq_nonneg _) (mul_nonneg hMx hL₀)
      _ ≤ (M/x^2) * L^3 + ((M/x^2) * L) * L^2 :=
        add_le_add (mul_le_mul_of_nonneg_left hL₃ hMx) le_rfl
      _ = _ := by ring
  have hTail : ‖∫ x in δ..1, dg x * E x‖ ≤ 2 * M * L^3 / δ := by
    have hMaj : ContinuousOn (fun x : ℝ => 2 * M * L^3 * (x^2)⁻¹) (uIcc δ 1) := by
      rw [uIcc_of_le hδ₁]
      exact continuousOn_const.mul (latePhaseTail_invSquare_continuous hδ)
    have hInt : IntervalIntegrable (fun x => ‖dg x * E x‖) volume δ 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hδ₁]
      exact (hcdg.mul hcE).norm
    refine (intervalIntegral.norm_integral_le_integral_norm hδ₁).trans ?_
    calc
      _ ≤ ∫ x in δ..1, 2 * M * L^3 * (x^2)⁻¹ := by
        refine intervalIntegral.integral_mono_on hδ₁ hInt hMaj.intervalIntegrable fun x hx => ?_
        rw [norm_mul, hEnorm, mul_one, ← div_eq_mul_inv]
        exact hdgBound x hx
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (latePhaseTail_invSquare_integral hδ hδ₁) (by positivity)
  have hEnds : ‖g 1 * E 1 - g δ * E δ‖ ≤ 2 * M * L^3 / δ := by
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_mul, hEnorm, mul_one]
    have h₁ := hgBound 1 ⟨hδ₁, le_rfl⟩
    have h₀ := hgBound δ ⟨le_rfl, hδ₁⟩
    exact (add_le_add h₁ h₀).trans_eq (by ring)
  have hCnorm : ‖C‖ = |t| := by simp only [C, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  change ‖∫ x in δ..1, E x * f x‖ ≤ _
  rw [mul_comm |t| δ, ← div_div]
  apply (le_div_iff₀ (abs_pos.mpr ht)).mpr
  rw [mul_comm _ |t|, ← hCnorm, ← norm_mul, hParts]
  exact (norm_sub_le _ _).trans ((add_le_add hEnds hTail).trans_eq (by ring))

end QG.Scalar.Scattering
