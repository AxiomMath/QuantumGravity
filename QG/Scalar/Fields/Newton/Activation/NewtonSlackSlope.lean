import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureOpticsBound
import QG.Scalar.Fields.Newton.Activation.NewtonPolynomialSlope
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft

/-! Slope and size bounds on the ordered slack comparison. -/

noncomputable section

open Set
open scoped Polynomial

namespace QG.Scalar.Fields

open Scattering
open private smoothTransition_deriv_bounded from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureOpticsBound

set_option autoImplicit false

/-- The first-jet approximation makes the slack polynomial Lipschitz on
its full approximation interval, with a constant linear in the height. -/
theorem newton_slack_slope {a : ℝ} (ha : 0 < a) :
    ∃ D ≥ (1 : ℝ), ∀ (p : ℝ[X]) (j : ℕ) {C h : ℝ}, 1 ≤ h →
      (∀ s ∈ Icc (-C) C,
        |iteratedDeriv 1 p.eval s -
          iteratedDeriv 1 (fun u => Real.smoothTransition (h * u / a ^ 3 - 1)) s| ≤
          Real.exp (-8 * (j : ℝ) ^ 4)) →
      ∀ t : ℝ, |t| ≤ C → ∀ s ∈ Icc (-C) C, |p.eval s - p.eval t| ≤ D * h * |s - t| := by
  obtain ⟨T, hT, hTransition⟩ := smoothTransition_deriv_bounded
  let D := 1 + T / a ^ 3
  refine ⟨D, le_add_of_nonneg_right (by positivity), ?_⟩
  intro p j C h hh hJet t ht s hs
  have hDeriv (u : ℝ) (hu : u ∈ Icc (-C) C) : |deriv p.eval u| ≤ D * h := calc
    _ ≤ 1 + T * (h / a ^ 3) := newton_slack_deriv_bound p j ha hh hTransition hJet u hu
    _ ≤ h + T * (h / a ^ 3) := add_le_add hh le_rfl
    _ = D * h := by dsimp only [D]; ring
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-C) C).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => p.differentiableAt (x := x))
      (fun x hx => by simpa only [Real.norm_eq_abs] using hDeriv x hx)
      (abs_le.mp ht) hs

/-- The reference-ball bound covers both the ordered length symbol and the
uniform bound used for the physical length operator. -/
theorem newton_length_bound {a h : ℝ} (ha : 0 < a) (hh : 1 ≤ h) {z : ℝ × ℝ × ℝ}
    (hz : ‖z‖ ≤ 16 * a) : trialOrderedLengthBound h a ≤ (16 * a) ^ 2 * (33 * a) ∧
      |trialOrderedLengthSymbol a h z| ≤ (16 * a) ^ 2 * (33 * a) := by
  let d := a / h ^ 2
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hdA : d ≤ a := div_le_self ha.le (one_le_pow₀ hh)
  constructor
  · unfold trialOrderedLengthBound
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith only [ha]) 2)
      (show 16 * a + d ≤ 33 * a by linarith only [ha, hdA]) (by positivity) (sq_nonneg _)
  · let b := 1 - Real.smoothTransition (z.1 / (4 * a) - 1)
    let v := b * z.1
    let p := b * z.2.1
    have hb : |b| ≤ 1 := by
      dsimp only [b]
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
      exact sub_le_self _ (Real.smoothTransition.nonneg _)
    have hz₁ : |z.1| ≤ 16 * a := (norm_fst_le z).trans hz
    have hz₂ : |z.2.1| ≤ 16 * a := (norm_fst_le z.2).trans ((norm_snd_le z).trans hz)
    have hCut (u : ℝ) (hu : |u| ≤ 16 * a) : |b * u| ≤ 16 * a := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg u) hb).trans hu
    have hv : |v| ≤ 16 * a := hCut _ hz₁
    have hp : |p| ≤ 16 * a := hCut _ hz₂
    have hRoot : Real.sqrt (p ^ 2 + d ^ 2) ≤ 17 * a := calc
      _ ≤ |p| + d := by
        rw [Real.sqrt_le_iff]
        exact ⟨by positivity, by nlinarith only [sq_abs p, mul_nonneg (abs_nonneg p) hd]⟩
      _ ≤ _ := by linarith only [hp, hdA]
    have hGap : |v - Real.sqrt (p ^ 2 + d ^ 2)| ≤ 33 * a := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      linarith only [hv, hRoot]
    change |v ^ 2 * (v - Real.sqrt (p ^ 2 + d ^ 2))| ≤ _
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hv 2) hGap (abs_nonneg _) (sq_nonneg _)

end QG.Scalar.Fields
