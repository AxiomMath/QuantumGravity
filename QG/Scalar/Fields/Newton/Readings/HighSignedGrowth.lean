import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedExit
import Mathlib.Analysis.Calculus.MeanValue

/-! A signed-interval growth bound from a comparable energy and cubic work. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

set_option autoImplicit false

/-- The squared energy comparison and cubic work bound improve the
closed bound on each shorter signed interval to a strict bound. -/
theorem high_signed_growth {C K : ℝ} (hC : 1 ≤ C) (hK : 0 < K) :
    ∃ δ > (0 : ℝ), ∀ {τ d : ℝ} {p A : ℝ → ℝ},
      0 ≤ τ → 0 < d → τ * d ≤ δ → ContinuousOn p (Icc (-τ) τ) → p 0 ≤ d →
      (∀ T, 0 < T → T ≤ τ → (∀ s, |s| ≤ T → p s ≤ 2 * C * d) →
        ∀ s, |s| ≤ T → 0 ≤ p s ∧ p s ^ 2 ≤ C * A s ∧ A s ≤ C * p s ^ 2 ∧
          ∃ w, HasDerivAt A w s ∧ |w| ≤ K * p s ^ 3) →
      ∀ s, |s| ≤ τ → p s < 2 * C * d := by
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  let D := 8 * K * C ^ 2
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D⁻¹, inv_pos.mpr hD, ?_⟩
  intro τ d p A _hτ hd hSmall hp hp₀ hStep
  have hCap : 0 < 2 * C * d := by positivity
  have hStart : p 0 < 2 * C * d := hp₀.trans_lt (by
    simpa only [one_mul] using mul_lt_mul_of_pos_right (by linarith only [hC] : 1 < 2 * C) hd)
  suffices hStrict : ∀ s, |s| ≤ τ → p s < 2 * C * d ∧ p s < 2 * C * d by
    exact fun s hs => (hStrict s hs).1
  refine QG.Scalar.Laboratory.newton_signed_exit hp hp ⟨hStart, hStart⟩ ?_
  intro T hT hTτ hClosed s hs
  have hAt := hStep T hT hTτ fun u hu => (hClosed u hu).1
  have hZero : |(0 : ℝ)| ≤ T := by simpa only [abs_zero] using hT.le
  have hA₀ : A 0 ≤ C * d ^ 2 :=
    (hAt 0 hZero).2.2.1.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hAt 0 hZero).1 hp₀ 2) hC₀.le)
  have hDiff (u : ℝ) (hu : u ∈ Icc (-T) T) : DifferentiableAt ℝ A u :=
    ((hAt u (abs_le.mpr hu)).2.2.2.choose_spec.1).differentiableAt
  have hSpeed (u : ℝ) (hu : u ∈ Icc (-T) T) : ‖deriv A u‖ ≤ K * (2 * C * d) ^ 3 := by
    have hu' := abs_le.mpr hu
    obtain ⟨w, hDeriv, hBound⟩ := (hAt u hu').2.2.2
    rw [hDeriv.deriv, Real.norm_eq_abs]
    exact hBound.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hAt u hu').1 (hClosed u hu').1 3) hK.le)
  have hMean := (convex_Icc (-T) T).norm_image_sub_le_of_norm_deriv_le
    hDiff hSpeed (abs_le.mp hZero) (abs_le.mp hs)
  have hBudget : D * (T * d) ≤ 1 := calc
    _ ≤ D * (τ * d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTτ hd.le) hD.le
    _ ≤ D * D⁻¹ := mul_le_mul_of_nonneg_left hSmall hD.le
    _ = 1 := mul_inv_cancel₀ hD.ne'
  have hDrift : |A s - A 0| ≤ C * d ^ 2 := calc
    _ ≤ K * (2 * C * d) ^ 3 * |s| := by
      simpa only [Real.norm_eq_abs, sub_zero] using hMean
    _ ≤ K * (2 * C * d) ^ 3 * T := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = (C * d ^ 2) * (D * (T * d)) := by dsimp only [D]; ring
    _ ≤ C * d ^ 2 := mul_le_of_le_one_right (by positivity) hBudget
  have hAₛ : A s ≤ 2 * (C * d ^ 2) := by
    linarith only [hA₀, (le_abs_self (A s - A 0)).trans hDrift]
  have hSq : p s ^ 2 < (2 * C * d) ^ 2 := calc
    _ ≤ C * A s := (hAt s hs).2.1
    _ ≤ C * (2 * (C * d ^ 2)) := mul_le_mul_of_nonneg_left hAₛ hC₀.le
    _ < _ := by nlinarith only [show 0 < (C * d) ^ 2 by positivity]
  have hFinal := (sq_lt_sq₀ (hAt s hs).1 hCap.le).mp hSq
  exact ⟨hFinal, hFinal⟩

end QG.Scalar.Fields
