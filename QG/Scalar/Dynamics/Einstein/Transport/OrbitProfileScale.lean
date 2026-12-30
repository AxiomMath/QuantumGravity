import QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets

/-! Rescaling both occupation variables of the Newton profile. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open QG.Scalar.Fields

set_option autoImplicit false

private theorem newton_colour_cut_scale {R : ℝ} (hR : 0 < R) (δ a j q y : ℝ) :
    newtonColourCut δ a j (R^2 * q) (R^2 * y) = newtonColourCut (δ / R) a j q y := by
  have hZero : R^2 * q = 0 ↔ q = 0 := by
    simp [mul_eq_zero, hR.ne']
  have hRatio (b z : ℝ) : b * (R^2 * z) / δ^2 = b * z / (δ / R)^2 := by
    rw [div_pow, div_div_eq_mul_div]
    ring
  simp only [newtonColourCut, hZero, hRatio]

/-- The logarithmic profile and its derivative rescale with the quadratic
occupation variable. -/
theorem orbit_profile_log {R : ℝ} (hR : 0 < R) (δ a j q : ℝ) :
    newtonColourLogFactor δ a j (R^2 * q) = newtonColourLogFactor (δ / R) a j q ∧
    R^2 * deriv (newtonColourLogFactor δ a j) (R^2 * q) =
      deriv (newtonColourLogFactor (δ / R) a j) q := by
  have hScale : (fun s => newtonColourLogFactor δ a j (R^2 * s)) =
      newtonColourLogFactor (δ / R) a j := by
    funext s
    simpa only [newtonColourLogFactor, mul_zero] using newton_colour_cut_scale hR δ a j s 0
  refine ⟨congrFun hScale q, ?_⟩
  rw [← hScale, deriv_comp_mul_left, smul_eq_mul]

/-- The affine profile has the same quadratic scaling of its value and
derivative. -/
theorem orbit_profile_affine {R : ℝ} (hR : 0 < R) (δ j q : ℝ) :
    newtonColourAffineFactor δ j (R^2 * q) = newtonColourAffineFactor (δ / R) j q ∧
    R^2 * deriv (newtonColourAffineFactor δ j) (R^2 * q) =
      deriv (newtonColourAffineFactor (δ / R) j) q := by
  have hScale : (fun s => newtonColourAffineFactor δ j (R^2 * s)) =
      newtonColourAffineFactor (δ / R) j := by
    funext s
    simpa only [newtonColourAffineFactor, mul_zero] using newton_colour_cut_scale hR δ 0 j 0 s
  refine ⟨congrFun hScale q, ?_⟩
  rw [← hScale, deriv_comp_mul_left, smul_eq_mul]

end QG.Scalar.Dynamics.Einstein
