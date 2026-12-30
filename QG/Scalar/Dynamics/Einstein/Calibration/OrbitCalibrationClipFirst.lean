import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationClip

/-! Uniform cutoff coefficient and first-variation estimates. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open Fields

set_option autoImplicit false
set_option maxHeartbeats 2000000

local notation "E" => (screenSpace : Type)
local notation "P" => orbitTaperForm

theorem orbit_taper_form_one_bound (j : ℕ) (i : Fin 2) (x w : E) :
    |P j i x w| ≤ orbitTaperNorm j i x * ‖w‖ :=
  (orbit_taper_form_bound j i x w).trans
    (mul_le_mul_of_nonneg_left (orbit_taper_norm_le j i w) (orbit_taper_norm_nonneg j i x))

/-- Bounds on the six scalar coefficients at nonzero band mass. Keeping
both taper norms in the global derivative coefficients preserves the
weights for variations in directions of large global mass. -/
theorem orbit_clip_coefficient_bounds :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : ℕ) (x : E),
      let a := orbitTaperNorm j 0 x
      let b := orbitTaperNorm j 1 x
      let s := P j 0 x x
      let t := P j 1 x x
      let F := orbitBandFactor j
      let G := orbitGlobalFactor j
      0 < a →
        a^4 * |F s * G t| ≤ K ∧
        a^6 * |deriv F s * G t| ≤ K ∧
        a^4 * b^2 * |F s * deriv G t| ≤ K ∧
        a^8 * |deriv (deriv F) s * G t| ≤ K ∧
        a^6 * b^2 * |deriv F s * deriv G t| ≤ K ∧
        a^4 * b^4 * |F s * deriv (deriv G) t| ≤ K := by
  obtain ⟨K, hK, hBounds⟩ := orbit_calibration_factors_derivative_bounds
  refine ⟨K^2, sq_nonneg K, fun j x => ?_⟩
  dsimp only
  intro ha
  let a := orbitTaperNorm j 0 x
  let b := orbitTaperNorm j 1 x
  have hb : 0 < b := ha.trans_le (orbit_taper_norm_mono j x)
  rw [show P j 0 x x = a^2 from orbit_taper_form_diag j 0 x,
    show P j 1 x x = b^2 from orbit_taper_form_diag j 1 x]
  have hBand := hBounds j (a^2) (sq_pos_of_pos ha)
  have hGlobal := hBounds j (b^2) (sq_pos_of_pos hb)
  obtain ⟨hF, hF', hF'', _, _, _⟩ := hBand
  obtain ⟨_, _, _, hG, hG', hG''⟩ := hGlobal
  have hProduct {u v : ℝ} (hv : 0 ≤ v) (hU : u ≤ K) (hV : v ≤ K) :
      u * v ≤ K^2 := by
    rw [pow_two]
    exact mul_le_mul hU hV hv hK
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      _ = ((a^2)^2 * |orbitBandFactor j (a^2)|) * |orbitGlobalFactor j (b^2)| := by
        rw [abs_mul]
        ring
      _ ≤ _ := hProduct (abs_nonneg _) hF hG
  · calc
      _ = ((a^2)^3 * |deriv (orbitBandFactor j) (a^2)|) * |orbitGlobalFactor j (b^2)| := by
        rw [abs_mul]
        ring
      _ ≤ _ := hProduct (abs_nonneg _) hF' hG
  · calc
      _ = ((a^2)^2 * |orbitBandFactor j (a^2)|) * (b^2 * |deriv (orbitGlobalFactor j) (b^2)|) := by
        rw [abs_mul]
        ring
      _ ≤ _ := hProduct (by positivity) hF hG'
  · calc
      _ = ((a^2)^4 * |deriv (deriv (orbitBandFactor j)) (a^2)|) *
          |orbitGlobalFactor j (b^2)| := by
        rw [abs_mul]
        ring
      _ ≤ _ := hProduct (abs_nonneg _) hF'' hG
  · calc
      _ = ((a^2)^3 * |deriv (orbitBandFactor j) (a^2)|) *
          (b^2 * |deriv (orbitGlobalFactor j) (b^2)|) := by
        rw [abs_mul]
        ring
      _ ≤ _ := hProduct (by positivity) hF' hG'
  · calc
      _ = ((a^2)^2 * |orbitBandFactor j (a^2)|) *
          ((b^2)^2 * |deriv (deriv (orbitGlobalFactor j)) (b^2)|) := by
        rw [abs_mul]
        ring
      _ ≤ _ := hProduct (by positivity) hF hG''

private theorem abs_scaled_pair (r x y : ℝ) (hr : 0 ≤ r) :
    r * |2 * (x + y)| ≤ 2 * (r * |x| + r * |y|) := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ r * (2 * (|x| + |y|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)) hr
    _ = _ := by ring

/-- Uniform value and first derivative bounds, with the polarized reading
retained in the estimate for the tested direction. -/
theorem orbit_clip_first_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (x v w : E),
      let a := orbitTaperNorm j 0 x
      a^4 * |orbitClip j x| ≤ C ∧
      a^5 * |fderiv ℝ (orbitClip j) x w| ≤ C * ‖w‖ ∧
      a^6 * |fderiv ℝ (orbitClip j) x v| ≤ C * orbitTaperCross j x v := by
  obtain ⟨K, hK, hCoef⟩ := orbit_clip_coefficient_bounds
  refine ⟨4*K, by positivity, fun j x v w => ?_⟩
  dsimp only
  let a := orbitTaperNorm j 0 x
  let b := orbitTaperNorm j 1 x
  change a^4 * |orbitClip j x| ≤ 4*K ∧
    a^5 * |fderiv ℝ (orbitClip j) x w| ≤ 4*K * ‖w‖ ∧
    a^6 * |fderiv ℝ (orbitClip j) x v| ≤ 4*K * orbitTaperCross j x v
  have ha : 0 ≤ a := orbit_taper_norm_nonneg j 0 x
  have hab : a ≤ b := orbit_taper_norm_mono j x
  have hb : 0 ≤ b := ha.trans hab
  by_cases hz : a = 0
  · simp only [hz, zero_pow (by decide : (4 : ℕ) ≠ 0), zero_pow (by decide : (5 : ℕ) ≠ 0),
      zero_pow (by decide : (6 : ℕ) ≠ 0), zero_mul]
    exact ⟨by positivity, by positivity,
      mul_nonneg (by positivity) (orbit_taper_cross_nonneg j x v)⟩
  let s := P j 0 x x
  let t := P j 1 x x
  let F := orbitBandFactor j
  let G := orbitGlobalFactor j
  let A := deriv F s * G t
  let B := F s * deriv G t
  obtain ⟨hValue, hA, hB, _, _, _⟩ := hCoef j x (lt_of_le_of_ne ha (Ne.symm hz))
  change a^6 * |A| ≤ K at hA
  change a^4 * b^2 * |B| ≤ K at hB
  have hScale : a^5 * b ≤ a^4 * b^2 := by
    calc
      _ = (a^4 * b) * a := by ring
      _ ≤ (a^4 * b) * b := mul_le_mul_of_nonneg_left hab (by positivity)
      _ = _ := by ring
  have hScale' : a^6 ≤ a^5 * b := by
    rw [show a^6 = a^5 * a by ring]
    exact mul_le_mul_of_nonneg_left hab (by positivity)
  have hBv : a^6 * |B| ≤ K :=
    (mul_le_mul_of_nonneg_right (hScale'.trans hScale) (abs_nonneg _)).trans hB
  have hBw : a^5 * b * |B| ≤ K :=
    (mul_le_mul_of_nonneg_right hScale (abs_nonneg _)).trans hB
  have hAw : a^5 * |A * P j 0 x w| ≤ K * ‖w‖ := by
    rw [abs_mul, ← mul_assoc]
    calc
      _ ≤ (a^5 * |A|) * (a * ‖w‖) :=
        mul_le_mul_of_nonneg_left (orbit_taper_form_one_bound j 0 x w) (by positivity)
      _ = (a^6 * |A|) * ‖w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  have hBw' : a^5 * |B * P j 1 x w| ≤ K * ‖w‖ := by
    rw [abs_mul, ← mul_assoc]
    calc
      _ ≤ (a^5 * |B|) * (b * ‖w‖) :=
        mul_le_mul_of_nonneg_left (orbit_taper_form_one_bound j 1 x w) (by positivity)
      _ = (a^5 * b * |B|) * ‖w‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hBw (norm_nonneg _)
  refine ⟨hValue.trans (by linarith), ?_, ?_⟩
  · rw [orbit_clip_fderiv]
    change a^5 * |2 * (A * P j 0 x w + B * P j 1 x w)| ≤ _
    calc
      _ ≤ 2 * (a^5 * |A * P j 0 x w| + a^5 * |B * P j 1 x w|) :=
        abs_scaled_pair _ _ _ (by positivity)
      _ ≤ 2 * (K * ‖w‖ + K * ‖w‖) := mul_le_mul_of_nonneg_left (add_le_add hAw hBw') (by norm_num)
      _ = _ := by ring
  · rw [orbit_clip_fderiv]
    change a^6 * |2 * (A * P j 0 x v + B * P j 1 x v)| ≤ _
    have hP : 2 * K ≤ 4 * K := by linarith
    calc
      _ ≤ 2 * (a^6 * |A * P j 0 x v| + a^6 * |B * P j 1 x v|) :=
        abs_scaled_pair _ _ _ (by positivity)
      _ ≤ 2 * (K * |P j 0 x v| + K * |P j 1 x v|) := by
        simp only [abs_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right hA (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hBv (abs_nonneg _))) (by norm_num)
      _ = (2 * K) * orbitTaperCross j x v := by unfold orbitTaperCross; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hP (orbit_taper_cross_nonneg j x v)

end QG.Scalar.Dynamics.Einstein
