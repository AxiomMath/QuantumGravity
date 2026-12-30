import QG.Scalar.Laboratory.Newton.Densities.NewtonCenterTest
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialLocalizedCutoffs

/-! The two center terms are bounded by the intensity mass and an L² pairing. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Scattering
open QG.Scalar.Geometry.Dirichlet (freeSpace)
open private centerPair centerPair_apply from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private norm_sq_L2 from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPosition
open private center_intensity_integral from QG.Scalar.Laboratory.Newton.Densities.NewtonCenterTest

set_option autoImplicit false

private abbrev E := ↥freeSpace

theorem broad_thin_integral {θ θ' : Space3 → ℝ} {ℓ R P D M : ℝ}
    (L : TrialEinsteinCenterOperators trialPositionBump θ θ' ℓ R)
    (hθ : Measurable θ) (hθ₁ : ∀ k, |θ k| ≤ 1)
    (hθR : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0)
    (hP : 0 ≤ P) (hD : 0 ≤ D) (hM : 0 ≤ M)
    {x v : E} (hx : weakNorm x ≤ 1)
    (hv : ∀ᵐ b ∂volume, ‖L.wave b v‖ ≤ P)
    {d a : Space3 → ℝ} (hd : MemLp d 2 volume) (hNorm : ‖hd.toLp d‖ ≤ D)
    (ha : ∀ b, |a b| ≤ M) :
    |∫ b, ‖L.wave b x‖ ^ 2 * a b + d b * centerPair (L.wave b) x v| ≤ M + 2 * D * P := by
  obtain ⟨hIntensity, hMass⟩ := center_intensity_integral L hθ hθ₁ hθR x hx
  let g (b : Space3) := ‖L.wave b x‖
  have hg : MemLp g 2 volume :=
    ((memLp_congr_ae (trialEinsteinTaperedPosition_ae L hθ hθ₁ hθR x)).mp (Lp.memLp _)).norm
  have hProd : Integrable (fun b => ‖d b‖ * g b) := hd.norm.integrable_mul hg
  have hDSq : (∫ b, ‖d b‖ ^ 2) = ‖hd.toLp d‖ ^ 2 := by
    rw [norm_sq_L2 (hd.toLp d)]
    exact integral_congr_ae (hd.coeFn_toLp.symm.mono fun _ hb =>
      congrArg (fun t : ℝ => ‖t‖ ^ 2) hb)
  have hCS : (∫ b, ‖d b‖ * g b) ≤ D := by
    have h := integral_mul_norm_le_Lp_mul_Lq (f := d) (g := g) Real.HolderConjugate.two_two
      (by simpa only [ENNReal.ofReal_ofNat] using hd)
      (by simpa only [ENNReal.ofReal_ofNat] using hg)
    have hgNorm (b : Space3) : ‖g b‖ = g b := Real.norm_of_nonneg (norm_nonneg _)
    simp only [hgNorm, Real.rpow_ofNat, ← Real.sqrt_eq_rpow, hDSq,
      Real.sqrt_sq (norm_nonneg _)] at h
    have hSqrt : Real.sqrt (∫ b, g b ^ 2) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hMass
    exact h.trans ((mul_le_mul hNorm hSqrt (Real.sqrt_nonneg _) hD).trans_eq (mul_one _))
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((hIntensity.mul_const M).add (hProd.const_mul (2 * P)))
    ?_).trans ?_
  · filter_upwards [hv] with b hb
    have hPair : |centerPair (L.wave b) x v| ≤ (2 * P) * g b := by
      rw [centerPair_apply, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ ≤ 2 * (g b * ‖L.wave b v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
        _ ≤ 2 * (g b * P) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) (by norm_num)
        _ = _ := by ring
    calc
      _ ≤ |‖L.wave b x‖ ^ 2 * a b| + |d b * centerPair (L.wave b) x v| := by
        rw [Real.norm_eq_abs]
        exact abs_add_le _ _
      _ ≤ ‖L.wave b x‖ ^ 2 * M + (2 * P) * (‖d b‖ * g b) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), ← Real.norm_eq_abs (d b)]
        refine add_le_add (mul_le_mul_of_nonneg_left (ha b) (sq_nonneg _)) ?_
        exact (mul_le_mul_of_nonneg_left hPair (norm_nonneg _)).trans_eq (by ring)
  · change (∫ b, ‖L.wave b x‖ ^ 2 * M + (2 * P) * (‖d b‖ * g b)) ≤ _
    rw [integral_add (hIntensity.mul_const M) (hProd.const_mul (2 * P)),
      integral_mul_const, integral_const_mul]
    calc
      _ ≤ M + (2 * P) * D :=
        add_le_add (mul_le_of_le_one_left hM hMass) (mul_le_mul_of_nonneg_left hCS (by positivity))
      _ = _ := by ring

end QG.Scalar.Dynamics.Radiation
