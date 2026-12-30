import QG.Boson.Annulus

noncomputable section
open Filter
open scoped ComplexConjugate ContDiff SchwartzMap
namespace QG.Boson
open ScalarModel Annulus
open TensorTests (screenCoordinate contDiffAt_screenCoordinate)

private def profile (w : Space3 → ℝ) (a : Component) (b : Space3 → ℂ)
    (k : Space3) : Fibre :=
  (w k : ℂ) • (b k • screenCoordinate a k)

private theorem profile_contDiff (w : Space3 → ℝ) (a c : Component)
    {b : Space3 → ℂ} (hs : ContDiff ℝ ∞ b) (hz : 0 ∉ tsupport b)
    (hw : ∀ k : Space3, k ≠ 0 → ContDiffAt ℝ ∞ w k) :
    ContDiff ℝ ∞ (fun k => profile w a b k c) := by
  apply contDiff_iff_contDiffAt.2
  intro k
  by_cases hk : k = 0
  · subst k
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with k hk
    simp [profile, hk]
  · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp k (hw k hk)).mul
      (hs.contDiffAt.mul (contDiffAt_screenCoordinate a c hk))

private theorem profile_compact (w : Space3 → ℝ) (a c : Component)
    {b : Space3 → ℂ} (hc : HasCompactSupport b) :
    HasCompactSupport (fun k => profile w a b k c) :=
  (hc.mul_right (f' := fun k => screenCoordinate a k c)).mul_left (f := fun k => (w k : ℂ))

/-- A compactly supported smooth projected bump away from zero is the amplitude of a real label. -/
theorem projected_bump_label {h : ℝ} (hh : 0 < h) (a : Component) (b : Space3 → ℂ)
    (hs : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (hz : 0 ∉ tsupport b) :
    ∃ z : Label, amplitude h z = fun k => b k • screenCoordinate a k := by
  let w (k : Space3) := Real.sqrt (2 * h * ‖k‖)
  let d (k : Space3) := w k / ‖k‖
  have hw (k : Space3) (hk : k ≠ 0) : ContDiffAt ℝ ∞ w k :=
    (contDiffAt_const.mul (contDiffAt_norm ℝ hk)).sqrt
      (mul_ne_zero (by positivity) (norm_ne_zero_iff.mpr hk))
  have hd (k : Space3) (hk : k ≠ 0) : ContDiffAt ℝ ∞ d k :=
    (hw k hk).div (contDiffAt_norm ℝ hk) (norm_ne_zero_iff.mpr hk)
  let u (c : Component) := (profile_compact d a c hc).toSchwartzMap (profile_contDiff d a c hs hz hd)
  let v (c : Component) := (profile_compact w a c hc).toSchwartzMap (profile_contDiff w a c hs hz hw)
  have hus (k : Space3) : Screen k fun c => u c k :=
    screen_smul (d k : ℂ) (screen_smul (b k) (TensorTests.screenCoordinate_screen a k))
  have hvs (k : Space3) : Screen k fun c => v c k :=
    screen_smul (w k : ℂ) (screen_smul (b k) (TensorTests.screenCoordinate_screen a k))
  have huv (c : Component) (k : Space3) : (‖k‖ : ℂ) * u c k = v c k := by
    change (‖k‖ : ℂ) * ((d k : ℂ) * (b k * screenCoordinate a k c)) =
      (w k : ℂ) * (b k * screenCoordinate a k c)
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    dsimp only [d]
    by_cases hk : k = 0
    · subst k
      simp [w]
    · field_simp [norm_ne_zero_iff.mpr hk]
  have hfixed (c : Component) (k : Space3) :
      (‖k‖ : ℂ) * fixedPart (u c) k = fixedPart (v c) k := by
    change (‖k‖ : ℂ) * ((1 / 2 : ℂ) * (u c k + conj (u c (-k)))) =
      (1 / 2 : ℂ) * (v c k + conj (v c (-k)))
    have hr : (‖k‖ : ℂ) * conj (u c (-k)) = conj (v c (-k)) := by
      simpa only [map_mul, Complex.conj_ofReal, norm_neg] using congrArg conj (huv c (-k))
    rw [mul_left_comm, mul_add, huv, hr]
  obtain ⟨p, hp⟩ := fourierSlice_preimage (fun c => fixedPart (u c)) (fixedPart_screen hus)
    (fun c k => fixedPart_reflect (u c) k)
  obtain ⟨q, hq⟩ := fourierSlice_preimage (fun c => otherFixedPart (v c)) (otherFixedPart_screen hvs)
    (fun c k => otherFixedPart_reflect (v c) k)
  refine ⟨(p, q), ?_⟩
  funext k c
  change ((‖k‖ : ℂ) * fourierSlice p k c + Complex.I * fourierSlice q k c) /
    (w k : ℂ) = b k * screenCoordinate a k c
  rw [hp, hq, hfixed, fixedParts_sum]
  change (w k : ℂ) * (b k * screenCoordinate a k c) / (w k : ℂ) = _
  by_cases hk : k = 0
  · subst k
    simp [image_eq_zero_of_notMem_tsupport hz]
  · have hroot : (w k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr <| (Real.sqrt_pos.mpr (by positivity [norm_pos_iff.2 hk])).ne'
    exact mul_div_cancel_left₀ _ hroot

end QG.Boson
