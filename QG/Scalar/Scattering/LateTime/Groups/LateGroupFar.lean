import QG.Scalar.Scattering.LateTime.Groups.LateGroupInterval

/-! The discarded outer interval on a grouped radial principal-value arm. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

/-- A local quadratic phase model and a Lipschitz amplitude yield cancellation
on the positive-radius truncation of either signed arm. -/
theorem late_group_far (ϑ : Cutoff) {x δ η w t K D : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℂ}
    (hδ : δ ∈ Ioc (0 : ℝ) 1) (hη : η ∈ Ioc (0 : ℝ) 1) (hw : |w| ≤ 1)
    (ht : 1 ≤ |t| * |w| * δ * η^6) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, |ϑ.value r| ≤ K ∧ |deriv ϑ.value r| ≤ K)
    (hm : Measurable φ) (hf : ∀ y, ‖f y‖ ≤ D)
    (hl : ∀ y z, ‖f y - f z‖ ≤ D * (|t| * η^3) * |y-z|)
    (hp : ∀ y, f y ≠ 0 → ∃ b : ℝ, η ≤ |b| ∧
      ∀ u : ℝ, |u| ≤ η → |φ (y+u) - φ y - b*u| ≤ |u| ^ 2 / η) :
    ‖∫ r in δ..1, (ϑ.value r / (Real.pi*r) : ℝ) •
      (cis (-t * φ (x+w*r)) * f (x+w*r))‖ ≤ 48*K*D*η/δ := by
  let A := |t| * |w|
  have hA : 0 < A := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h hδ.1.le) (pow_nonneg hη.1.le 6)))
      (zero_lt_one.trans_le ht)
  let h := (A * η^2)⁻¹
  have hden : 0 < A * η^2 := mul_pos hA (pow_pos hη.1 2)
  have hh₀ : 0 < h := inv_pos.mpr hden
  have hcancel : (A * η^2) * h = 1 := mul_inv_cancel₀ hden.ne'
  have hscale : A * h * η^2 = 1 := (mul_right_comm A h (η^2)).trans hcancel
  have hsmall : h ≤ δ * η^4 := by
    apply (mul_le_mul_iff_right₀ hden).mp
    calc
      (A * η^2) * h = 1 := hcancel
      _ ≤ A * δ * η^6 := ht
      _ = (A * η^2) * (δ * η^4) := by ring
  have hsmall' : h ≤ δ*η :=
    hsmall.trans (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one hη.1.le hη.2 (by decide : 4 ≠ 0)) hδ.1.le)
  have hhη : h ∈ Ioc (0 : ℝ) η :=
    ⟨hh₀, hsmall'.trans (mul_le_of_le_one_left hη.1.le hδ.2)⟩

  let v (r : ℝ) := x+w*r
  let e (r : ℝ) := -t * φ (v r)
  let c (r : ℝ) := ϑ.value r / (Real.pi*r)
  let C := K/δ
  let F (r : ℝ) := c r • f (v r)
  have hC : 0 ≤ C := div_nonneg hK hδ.1.le
  have hvMeas : Measurable v := by unfold v; fun_prop
  have heMeas : Measurable e := measurable_const.mul (hm.comp hvMeas)
  have hLip : LipschitzWith ⟨D*(|t| *η^3), by positivity [hη.1]⟩ f :=
    LipschitzWith.of_dist_le_mul fun y z => by
      change dist (f y) (f z) ≤ (D*(|t| *η^3)) * dist y z
      simpa only [dist_eq_norm, Real.norm_eq_abs] using hl y z
  have hFMeas : Measurable F :=
    ((ϑ.smooth 0).continuous.measurable.div (by fun_prop)).smul
      (hLip.continuous.measurable.comp hvMeas)
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hπδ (r : ℝ) (hr : r ∈ Icc δ 1) : δ ≤ Real.pi*r :=
    hr.1.trans (le_mul_of_one_le_left (hδ.1.le.trans hr.1) hπ)
  have hcut (r : ℝ) (hr : r ∈ Icc δ 1) : |c r| ≤ C := by
    have hr₀ : 0 < r := hδ.1.trans_le hr.1
    change |ϑ.value r / (Real.pi*r)| ≤ K/δ
    rw [abs_div, abs_of_pos (mul_pos Real.pi_pos hr₀)]
    exact (div_le_div_of_nonneg_right (hc r ⟨hr₀.le, hr.2⟩).1
      (mul_nonneg Real.pi_pos.le hr₀.le)).trans
      (div_le_div_of_nonneg_left hK hδ.1 (hπδ r hr))
  have hcutChange (r s : ℝ) (hr : r ∈ Icc δ 1) (hs : s ∈ Icc δ 1)
      (hrs : |r-s| ≤ h) : |c r - c s| ≤ 2*C*η := by
    have hr₀ : 0 < r := hδ.1.trans_le hr.1
    have hs₀ : 0 < s := hδ.1.trans_le hs.1
    have hϑ : |ϑ.value r - ϑ.value s| ≤ K * |r-s| := by
      simpa only [Real.norm_eq_abs] using
        (convex_Icc δ 1).norm_image_sub_le_of_norm_deriv_le
          (fun q _ => (ϑ.smooth 1).differentiable one_ne_zero q)
          (fun q hq => by simpa only [Real.norm_eq_abs] using
            (hc q ⟨hδ.1.le.trans hq.1, hq.2⟩).2) hs hr
    have hratio : |(s-r)/r| ≤ η := by
      rw [abs_div, abs_of_pos hr₀, abs_sub_comm s r]
      exact (div_le_iff₀ hr₀).mpr
        (hrs.trans (hsmall'.trans (by
          simpa only [mul_comm] using mul_le_mul_of_nonneg_right hr.1 hη.1.le)))
    have hfirst : |(ϑ.value r - ϑ.value s)/(Real.pi*r)| ≤ C*η := by
      rw [abs_div, abs_of_pos (mul_pos Real.pi_pos hr₀)]
      calc
        _ ≤ (K * η) / (Real.pi*r) :=
          div_le_div_of_nonneg_right
            (hϑ.trans (mul_le_mul_of_nonneg_left (hrs.trans hhη.2) hK))
            (mul_nonneg Real.pi_pos.le hr₀.le)
        _ ≤ (K * η) / δ := div_le_div_of_nonneg_left (mul_nonneg hK hη.1.le) hδ.1 (hπδ r hr)
        _ = C * η := by dsimp only [C]; ring
    have hsplit : c r - c s = (ϑ.value r - ϑ.value s)/(Real.pi*r) + c s * ((s-r)/r) := by
      dsimp only [c]
      field_simp [Real.pi_ne_zero, hr₀.ne', hs₀.ne']
      ring
    calc
      _ ≤ |(ϑ.value r - ϑ.value s)/(Real.pi*r)| + |c s * ((s-r)/r)| := by
        rw [hsplit]
        exact abs_add_le _ _
      _ ≤ C*η + C*η := by
        rw [abs_mul]
        exact add_le_add hfirst (mul_le_mul (hcut s hs) hratio (abs_nonneg _) hC)
      _ = 2*C*η := by ring
  have hAmp (r : ℝ) (hr : r ∈ Icc δ 1) : ‖F r‖ ≤ 3*(C*D) := by
    change ‖c r • f (v r)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hcut r hr) (hf _) (norm_nonneg _) hC).trans
      (by nlinarith only [mul_nonneg hC hD])
  have hAmpChange (r : ℝ) (hr : r ∈ Icc δ 1) (s : ℝ) (hs : s ∈ Icc δ 1)
      (hrs : |r-s| ≤ h) : ‖F r - F s‖ ≤ (3*(C*D))*η := by
    have hvel : |v r - v s| = |w| * |r-s| := by
      rw [show v r - v s = w*(r-s) by dsimp only [v]; ring, abs_mul]
    have hfield : ‖f (v r) - f (v s)‖ ≤ D*η := by
      calc
        _ ≤ D*(|t| *η^3)* |v r - v s| := hl _ _
        _ ≤ D*(|t| *η^3)*(|w| *h) := by
          rw [hvel]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrs (abs_nonneg _))
            (by positivity [hη.1])
        _ = (D*η)*(A*h*η^2) := by dsimp only [A]; ring
        _ = D*η := by rw [hscale, mul_one]
    have hsplit : F r - F s =
        c r • (f (v r) - f (v s)) + (c r - c s) • f (v s) := by
      dsimp only [F]
      rw [smul_sub, sub_smul]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    exact (add_le_add (mul_le_mul (hcut r hr) hfield (norm_nonneg _) hC)
      (mul_le_mul (hcutChange r s hr hs hrs) (hf _) (norm_nonneg _) (by positivity [hη.1]))).trans_eq
      (by ring)

  have hdisplacement : |w| * h ≤ η^4 :=
    (mul_le_of_le_one_left hh₀.le hw).trans
      (hsmall.trans (mul_le_of_le_one_left (pow_nonneg hη.1.le _) hδ.2))
  have herror : |t| * ((|w| * h)^2 / η) ≤ η := by
    have hscaleError : |t| * ((|w| * h)^2 / η) = (A*h*η^2) * ((|w| * h) / η^3) := by
      dsimp only [A]
      field_simp [hη.1.ne']
    rw [hscaleError, hscale, one_mul]
    exact (div_le_iff₀ (pow_pos hη.1 3)).mpr (hdisplacement.trans_eq (by ring))
  have hModel (r : ℝ) (_ : r ∈ Icc δ 1) (hr : F r ≠ 0) :
      ∃ b : ℝ, 1 ≤ |b| *η ∧ ∀ u : ℝ, |u| ≤ 1 → |e (r+h*u) - e r - b*u| ≤ η := by
    have hF : f (v r) ≠ 0 := fun hz => hr (by simp only [F, hz, smul_zero])
    obtain ⟨b, hb, hφ⟩ := hp (v r) hF
    let b' := (-t) * b * (w*h)
    refine ⟨b', ?_, fun u hu => ?_⟩
    · calc
        1 = A * h * η^2 := hscale.symm
        _ = (A*h*η)*η := by ring
        _ ≤ (A*h* |b|)*η :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (mul_nonneg hA.le hh₀.le)) hη.1.le
        _ = |b'| *η := by
          simp only [b', A, abs_mul, abs_neg, abs_of_pos hh₀]
          ring
    · have hu₁ : |w*h*u| ≤ |w| *h := by
        rw [abs_mul, abs_mul, abs_of_pos hh₀]
        exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hh₀.le) hu
      have huη : |w*h*u| ≤ η :=
        (hu₁.trans hdisplacement).trans
          (pow_le_of_le_one hη.1.le hη.2 (by decide : 4 ≠ 0))
      have hphase : e (r+h*u) - e r - b'*u =
          (-t) * (φ (v r+w*h*u) - φ (v r) - b*(w*h*u)) := by
        have hv : v (r+h*u) = v r + w*h*u := by dsimp only [v]; ring
        dsimp only [e, b']
        rw [hv]
        ring
      rw [hphase, abs_mul, abs_neg]
      calc
        _ ≤ |t| * (|w*h*u| ^2/η) :=
          mul_le_mul_of_nonneg_left (hφ (w*h*u) huη) (abs_nonneg _)
        _ ≤ |t| * ((|w| *h)^2/η) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) hu₁ 2) hη.1.le) (abs_nonneg _)
        _ ≤ η := herror
  have hbound := late_group_interval (e := e) (f := F) hδ hhη hη.2
    (show 0 ≤ 3*(C*D) by positivity) heMeas hFMeas hAmp hAmpChange hModel
  simpa only [e, F, v, c, mul_smul_comm, show 16*(3*(C*D))*η = 48*K*D*η/δ by
    dsimp only [C]; ring] using hbound

end QG.Scalar.Scattering
