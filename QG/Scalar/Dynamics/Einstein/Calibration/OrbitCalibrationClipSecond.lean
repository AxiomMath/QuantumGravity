import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationClipFirst

/-! A bound on the second variation with the polarized inputs retained. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open Fields

set_option autoImplicit false
set_option maxHeartbeats 2000000

local notation "E" => (screenSpace : Type)
local notation "P" => orbitTaperForm

private theorem scaled_hessian_product {r b K c p q W : ℝ}
    (hr : 0 ≤ r) (hq : |q| ≤ b * W) (hc : r * b * |c| ≤ K) (hW : 0 ≤ W) :
    r * |c * (p * q)| ≤ K * |p| * W := by
  simp only [abs_mul]
  calc
    _ = (r * |c| * |p|) * |q| := by ring
    _ ≤ (r * |c| * |p|) * (b * W) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ = (r * b * |c|) * |p| * W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) hW

private theorem scaled_hessian_pair {a K c p : ℝ} (ha : 0 ≤ a) (hc : a^6 * |c| ≤ K) :
    a^7 * |c * p| ≤ K * (a * |p|) := by
  rw [abs_mul]
  calc
    _ = (a^6 * |c|) * (a * |p|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

private theorem hessian_triangle (r p₀ p₁ p₂ p₃ q₀ q₁ : ℝ) (hr : 0 ≤ r) :
    r * |4 * (p₀ + p₁ + p₂ + p₃) + 2 * (q₀ + q₁)| ≤
      4 * (r * |p₀| + r * |p₁| + r * |p₂| + r * |p₃|) + 2 * (r * |q₀| + r * |q₁|) := by
  have hP : |p₀ + p₁ + p₂ + p₃| ≤ |p₀| + |p₁| + |p₂| + |p₃| :=
    (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have hQ := abs_add_le q₀ q₁
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hr).trans ?_
  simp only [abs_mul, show |(4 : ℝ)| = 4 by norm_num, show |(2 : ℝ)| = 2 by norm_num]
  calc
    _ ≤ r * (4 * (|p₀| + |p₁| + |p₂| + |p₃|) + 2 * (|q₀| + |q₁|)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hP (by norm_num))
        (mul_le_mul_of_nonneg_left hQ (by norm_num))) hr
    _ = _ := by ring

/-- The full Hessian has one contribution from a polarized pair of test
directions and one from a polarized pair with the base amplitude. -/
theorem orbit_clip_second_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (x v w : E),
      let a := orbitTaperNorm j 0 x
      a^7 * |fderiv ℝ (fderiv ℝ (orbitClip j)) x w v| ≤
        C * (a * orbitTaperCross j v w + orbitTaperCross j x v * ‖w‖) := by
  obtain ⟨K, hK, hCoef⟩ := orbit_clip_coefficient_bounds
  refine ⟨8*K, by positivity, fun j x v w => ?_⟩
  dsimp only
  let a := orbitTaperNorm j 0 x
  let b := orbitTaperNorm j 1 x
  change a^7 * |fderiv ℝ (fderiv ℝ (orbitClip j)) x w v| ≤
    8*K * (a * orbitTaperCross j v w + orbitTaperCross j x v * ‖w‖)
  have ha : 0 ≤ a := orbit_taper_norm_nonneg j 0 x
  have hab : a ≤ b := orbit_taper_norm_mono j x
  have hb : 0 ≤ b := ha.trans hab
  by_cases hz : a = 0
  · simp only [hz, zero_pow (by decide : (7 : ℕ) ≠ 0), zero_mul, zero_add]
    exact mul_nonneg (by positivity)
      (mul_nonneg (orbit_taper_cross_nonneg j x v) (norm_nonneg _))
  let s := P j 0 x x
  let t := P j 1 x x
  let F := orbitBandFactor j
  let G := orbitGlobalFactor j
  let A := deriv F s * G t
  let B := F s * deriv G t
  let D₀ := deriv (deriv F) s * G t
  let D₁ := deriv F s * deriv G t
  let D₂ := F s * deriv (deriv G) t
  obtain ⟨_, hA, hB, hD₀, hD₁, hD₂⟩ := hCoef j x (lt_of_le_of_ne ha (Ne.symm hz))
  change a^6 * |A| ≤ K at hA
  change a^4 * b^2 * |B| ≤ K at hB
  change a^8 * |D₀| ≤ K at hD₀
  change a^6 * b^2 * |D₁| ≤ K at hD₁
  change a^4 * b^4 * |D₂| ≤ K at hD₂
  have habSq : a^2 ≤ b^2 := pow_le_pow_left₀ ha hab _
  have hBv : a^6 * |B| ≤ K := by
    refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg B)).trans hB
    rw [show a^6 = a^4 * a^2 by ring]
    exact mul_le_mul_of_nonneg_left habSq (by positivity)
  have hD₀w : a^7 * a * |D₀| ≤ K := by
    rw [show a^7 * a = a^8 by ring]
    exact hD₀
  have hD₁w : a^7 * b * |D₁| ≤ K := by
    refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg D₁)).trans hD₁
    calc
      _ = (a^6 * b) * a := by ring
      _ ≤ (a^6 * b) * b := mul_le_mul_of_nonneg_left hab (by positivity)
      _ = _ := by ring
  have hD₁v : a^7 * a * |D₁| ≤ K := by
    refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg D₁)).trans hD₁
    rw [show a^7 * a = a^6 * a^2 by ring]
    exact mul_le_mul_of_nonneg_left habSq (by positivity)
  have hD₂w : a^7 * b * |D₂| ≤ K := by
    refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg D₂)).trans hD₂
    calc
      _ = (a^4 * b) * a^3 := by ring
      _ ≤ (a^4 * b) * b^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab _) (by positivity)
      _ = _ := by ring
  have hW₀ : |P j 0 x w| ≤ a * ‖w‖ := orbit_taper_form_one_bound j 0 x w
  have hW₁ : |P j 1 x w| ≤ b * ‖w‖ := orbit_taper_form_one_bound j 1 x w
  have hp₀ := scaled_hessian_product (p := P j 0 x v) (pow_nonneg ha 7) hW₀ hD₀w (norm_nonneg w)
  have hp₁ := scaled_hessian_product (p := P j 0 x v) (pow_nonneg ha 7) hW₁ hD₁w (norm_nonneg w)
  have hp₂ := scaled_hessian_product (p := P j 1 x v) (pow_nonneg ha 7) hW₀ hD₁v (norm_nonneg w)
  have hp₃ := scaled_hessian_product (p := P j 1 x v) (pow_nonneg ha 7) hW₁ hD₂w (norm_nonneg w)
  have hq₀ := scaled_hessian_pair (p := P j 0 v w) ha hA
  have hq₁ := scaled_hessian_pair (p := P j 1 v w) ha hBv
  have hFinal : 0 ≤ a * orbitTaperCross j v w :=
    mul_nonneg ha (orbit_taper_cross_nonneg j v w)
  rw [orbit_clip_second_fderiv]
  change a^7 * |4 * (D₀ * (P j 0 x v * P j 0 x w) + D₁ * (P j 0 x v * P j 1 x w) +
          D₁ * (P j 1 x v * P j 0 x w) + D₂ * (P j 1 x v * P j 1 x w)) +
          2 * (A * P j 0 v w + B * P j 1 v w)| ≤ _
  refine (hessian_triangle _ _ _ _ _ _ _ (pow_nonneg ha 7)).trans ?_
  calc
    _ ≤ 4 * (K * |P j 0 x v| * ‖w‖ + K * |P j 0 x v| * ‖w‖ +
        K * |P j 1 x v| * ‖w‖ + K * |P j 1 x v| * ‖w‖) +
        2 * (K * (a * |P j 0 v w|) + K * (a * |P j 1 v w|)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (add_le_add hp₀ hp₁) hp₂) hp₃) (by norm_num))
        (mul_le_mul_of_nonneg_left (add_le_add hq₀ hq₁) (by norm_num))
    _ = 8*K * (orbitTaperCross j x v * ‖w‖) + 2*K * (a * orbitTaperCross j v w) := by
      unfold orbitTaperCross
      ring
    _ ≤ _ := by
      rw [add_comm (a * orbitTaperCross j v w), mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith : 2*K ≤ 8*K) hFinal)

/-- All four cutoff bounds with a single constant, uniform in the stage and
the screen inputs. The inequalities include vanishing band mass. -/
theorem orbit_clip_derivative_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (x v w : E),
      let a := orbitTaperNorm j 0 x
      a^4 * |orbitClip j x| ≤ C ∧
      a^5 * |fderiv ℝ (orbitClip j) x w| ≤ C * ‖w‖ ∧
      a^6 * |fderiv ℝ (orbitClip j) x v| ≤ C * orbitTaperCross j x v ∧
      a^7 * |fderiv ℝ (fderiv ℝ (orbitClip j)) x w v| ≤
        C * (a * orbitTaperCross j v w + orbitTaperCross j x v * ‖w‖) := by
  obtain ⟨C₁, hC₁, hFirst⟩ := orbit_clip_first_bounds
  obtain ⟨C₂, _, hSecond⟩ := orbit_clip_second_bound
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun j x v w => ?_⟩
  obtain ⟨h₀, h₁, h₂⟩ := hFirst j x v w
  refine ⟨h₀.trans (le_max_left _ _),
    h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (orbit_taper_cross_nonneg j x v)), ?_⟩
  exact (hSecond j x v w).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (add_nonneg (mul_nonneg (orbit_taper_norm_nonneg j 0 x) (orbit_taper_cross_nonneg j v w))
        (mul_nonneg (orbit_taper_cross_nonneg j x v) (norm_nonneg _))))

end QG.Scalar.Dynamics.Einstein
