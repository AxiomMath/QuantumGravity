import QG.Scalar.Scattering.LateTime.Waves.LatePhaseTail

/-! Radial tails after rescaling the phase along an affine path. -/

noncomputable section
open MeasureTheory Set
namespace QG.Scalar.Scattering
open ScalarModel QG.Canonical.LogMass

set_option maxHeartbeats 650000 in
theorem late_radial_tail (ϑ : Cutoff) {x δ M L K h t : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hM : 0 ≤ M) (hL : 1 ≤ L) (hK : 0 ≤ K)
    (hh : h ≠ 0) (hh₁ : |h| ≤ 1) (ht : t ≠ 0)
    {f : ℝ → ℂ} {φ : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hφ : ContDiff ℝ 2 φ)
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, |ϑ.value r| ≤ K ∧ |deriv ϑ.value r| ≤ K)
    (hb : ∀ y ∈ Icc (x-1) (x+1), ‖f y‖ ≤ M ∧ ‖deriv f y‖ ≤ M ∧
      1 ≤ L * |deriv φ y| ∧ |deriv (deriv φ) y| ≤ L) :
    ‖∫ r in δ..1, (ϑ.value r / (Real.pi * r) : ℝ) •
      (cis (t * φ (x + h*r)) * f (x + h*r))‖ ≤
        12 * K * M * L^3 / (|t| * |h| * δ) := by
  let v (r : ℝ) := x + h*r
  let P (r : ℝ) := φ (v r) / h
  let dP (r : ℝ) := deriv φ (v r)
  let ddP (r : ℝ) := h * deriv (deriv φ) (v r)
  let A (r : ℝ) := (ϑ.value r : ℂ) * f (v r)
  let dA (r : ℝ) := (↑(deriv ϑ.value r) : ℂ) * f (v r) +
    (ϑ.value r : ℂ) * (h • deriv f (v r))
  let g (r : ℝ) := (A r / (r : ℂ)) / (Real.pi : ℂ)
  let dg (r : ℝ) := (dA r / (r : ℂ) - A r / (r : ℂ)^2) / (Real.pi : ℂ)
  have hπ : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hπ₀ : 0 ≤ Real.pi := Real.pi_pos.le
  have hv (r : ℝ) : HasDerivAt v h r := by
    simpa only [v, mul_one] using ((hasDerivAt_id' r).const_mul h).const_add x
  have hvC : Continuous v := continuous_iff_continuousAt.mpr fun r => (hv r).continuousAt
  have hLocation (r : ℝ) (hr : r ∈ Icc δ 1) : v r ∈ Icc (x-1) (x+1) := by
    have hr₀ : 0 ≤ r := hδ.le.trans hr.1
    have hRadius : |h*r| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hr₀]
      exact (mul_le_mul hh₁ hr.2 hr₀ zero_le_one).trans_eq (one_mul _)
    have ⟨hl, hu⟩ := abs_le.mp hRadius
    exact ⟨by dsimp only [v]; linarith, by dsimp only [v]; linarith⟩
  have hdφ : ContDiff ℝ 1 (deriv φ) := hφ.deriv'
  have hP (r : ℝ) : HasDerivAt P (dP r) r := by
    have hD := (((hφ.differentiable (by norm_num) (v r)).hasDerivAt.comp r (hv r)).div_const h)
    simpa only [P, dP, Function.comp_apply, mul_div_cancel_right₀ _ hh] using hD
  have hdP (r : ℝ) : HasDerivAt dP (ddP r) r := by
    have hD := (hdφ.differentiable (by norm_num) (v r)).hasDerivAt.comp r (hv r)
    exact hD.congr_deriv (mul_comm _ _)
  have hddP : Continuous ddP := continuous_const.mul (hdφ.continuous_deriv_one.comp hvC)
  have hA (r : ℝ) : HasDerivAt A (dA r) r := by
    have hCut := ((ϑ.smooth 1).differentiable (by norm_num) r).hasDerivAt.ofReal_comp
    have hF := (hf.differentiable (by norm_num) (v r)).hasDerivAt.scomp r (hv r)
    exact hCut.mul hF
  have hAC : Continuous A := continuous_iff_continuousAt.mpr fun r => (hA r).continuousAt
  have hdAC : Continuous dA :=
    ((Complex.continuous_ofReal.comp (ϑ.smooth 1).continuous_deriv_one).mul
      (hf.continuous.comp hvC)).add ((Complex.continuous_ofReal.comp (ϑ.smooth 0).continuous).mul
        ((hf.continuous_deriv_one.comp hvC).const_smul h))
  have hrNe (r : ℝ) (hr : r ∈ Icc δ 1) : (r : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hδ.trans_le hr.1).ne'
  have hg (r : ℝ) (hr : r ∈ Icc δ 1) : HasDerivAt g (dg r) r := by
    have hR : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 r := by
      exact (hasDerivAt_id' r).ofReal_comp
    have hG := ((hA r).div hR (hrNe r hr)).div_const (Real.pi : ℂ)
    refine hG.congr_deriv ?_
    unfold dg
    rw [mul_one]
    field_simp [hrNe r hr, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hdg : ContinuousOn dg (Icc δ 1) := by
    have hR : ContinuousOn (fun y : ℝ => (y : ℂ)) (Icc δ 1) := Complex.continuous_ofReal.continuousOn
    exact ((hdAC.continuousOn.div hR hrNe).sub
      (hAC.continuousOn.div (hR.pow 2) fun r hr => pow_ne_zero 2 (hrNe r hr))).div_const _
  have hBounds (r : ℝ) (hr : r ∈ Icc δ 1) : ‖g r‖ ≤ (3*K*M)/r ∧ ‖dg r‖ ≤ (3*K*M)/r^2 ∧
      1 ≤ L * |dP r| ∧ |ddP r| ≤ L := by
    have hr₀ : 0 < r := hδ.trans_le hr.1
    have hr2 : 0 < r^2 := sq_pos_of_pos hr₀
    have hrSq : r^2 ≤ r := by nlinarith [mul_nonneg hr₀.le (sub_nonneg.mpr hr.2)]
    obtain ⟨hCut, hCut'⟩ := hc r ⟨hr₀.le, hr.2⟩
    obtain ⟨hF, hF', hφ', hφ''⟩ := hb (v r) (hLocation r hr)
    have hAb : ‖A r‖ ≤ K * M := by
      simp only [A, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hCut hF (norm_nonneg _) hK
    have hFh : ‖h • deriv f (v r)‖ ≤ M := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul hh₁ hF' (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hdAb : ‖dA r‖ ≤ 2 * K * M := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact (add_le_add (mul_le_mul hCut' hF (norm_nonneg _) hK)
        (mul_le_mul hCut hFh (norm_nonneg _) hK)).trans_eq (by ring)
    refine ⟨?_, ?_, hφ', ?_⟩
    · change ‖(A r / (r : ℂ)) / (Real.pi : ℂ)‖ ≤ _
      rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hr₀.le, Real.norm_of_nonneg hπ₀]
      calc
        _ ≤ ‖A r‖ / r := div_le_self (div_nonneg (norm_nonneg _) hr₀.le) hπ
        _ ≤ (K*M)/r := div_le_div_of_nonneg_right hAb hr₀.le
        _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hK hM]) hr₀.le
    · change ‖(dA r / (r : ℂ) - A r / (r : ℂ)^2) / (Real.pi : ℂ)‖ ≤ _
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hπ₀]
      refine (div_le_self (norm_nonneg _) hπ).trans ((norm_sub_le _ _).trans ?_)
      simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₀.le]
      calc
        _ ≤ (2*K*M)/r + (K*M)/r^2 :=
          add_le_add (div_le_div_of_nonneg_right hdAb hr₀.le) (div_le_div_of_nonneg_right hAb hr2.le)
        _ ≤ (2*K*M)/r^2 + (K*M)/r^2 := add_le_add
          (div_le_div_of_nonneg_left (by positivity) hr2 hrSq) le_rfl
        _ = _ := by ring
    · change |h * deriv (deriv φ) (v r)| ≤ L
      rw [abs_mul]
      exact (mul_le_mul hh₁ hφ'' (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hTail := late_phase_tail hδ hδ₁ (show 0 ≤ 3*K*M by positivity) hL (mul_ne_zero ht hh)
    hg (fun r _ => hP r) (fun r _ => hdP r) hdg hddP.continuousOn hBounds
  have hPhase (r : ℝ) : (t*h) * P r = t * φ (v r) := by
    dsimp only [P]
    rw [mul_assoc, mul_comm h, div_mul_cancel₀ _ hh]
  have hIntegrand (r : ℝ) : cis ((t*h) * P r) * g r =
      (ϑ.value r / (Real.pi * r) : ℝ) • (cis (t * φ (x + h*r)) * f (x + h*r)) := by
    rw [hPhase, Complex.real_smul]
    dsimp only [g, v, A]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  simpa only [hIntegrand, abs_mul, show 4 * (3*K*M) * L^3 = 12*K*M*L^3 by ring] using hTail

end QG.Scalar.Scattering
