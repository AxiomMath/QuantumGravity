import QG.Scalar.Measurements.Area.Exterior.AreaExteriorTensorTail
import QG.Scalar.Measurements.Area.Exterior.AreaExteriorProfileBudget

/-! Momentum and angular prices before the final physical identification. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.ScalarModel.Null Set
open scoped ContDiff

namespace QG.Scalar.Laboratory

open private legendre_smooth from QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialWaveHighFrequencySeedFinite

/-- The literal radial ray defines a measurable Fourier coefficient. -/
theorem exteriorAngularRay_stronglyMeasurable {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {P : ℝ → ℂ} (hP : Continuous P) :
    StronglyMeasurable (exteriorAngularRay f P) := by
  unfold exteriorAngularRay
  simp only [exteriorAngularIntegral, intervalIntegral.integral_of_le
    (show (-1 : ℝ) ≤ 1 by norm_num)]
  let J (pr : ℝ × ℝ) (u : ℝ) :=
    Complex.exp (Complex.I * (pr.1 : ℂ) * (pr.2 : ℂ) * (1 + (u : ℂ))) * P u
  have hJ : Continuous (fun x : (ℝ × ℝ) × ℝ => J x.1 x.2) := by unfold J; fun_prop
  have hInner : StronglyMeasurable (fun pr : ℝ × ℝ => ∫ u in Ioc (-1 : ℝ) 1, J pr u) :=
    hJ.stronglyMeasurable.integral_prod_right'
  have hD : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hOuter : Continuous (fun pr : ℝ × ℝ => ((pr.2 * deriv f pr.2 : ℝ) : ℂ)) := by fun_prop
  exact (hOuter.stronglyMeasurable.mul hInner).integral_prod_right'
    (ν := volume.restrict (Ioi (0 : ℝ)))

/-- The tensor tail on the same zonal coefficient preserves the
high-frequency power and stays bounded all the way to zero. All
constants are those of the original radial profile and degree. -/
theorem areaExteriorZonalTensorTail {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioi 0) (n : ℕ) {l : ℕ} (hl : 0 < l)
    (hMom : ∀ i : Fin n, (∫ r in Ioi 0, (r⁻¹)^(i.val+1) * deriv f r) = 0) :
    let F := exteriorAngularRay f (areaExteriorZonal l)
    let C := ((l : ℝ)+1)^(2*n+4) * areaExteriorRadialCost f n
    let D := 4 * ∫ r, |r^2 * deriv f r|
    IntegrableOn (fun q => F q / (q : ℂ)) (Ioi 0) ∧
    (∀ p : ℝ, 1 ≤ p → ‖areaExteriorTensorTail F p‖ ≤ (2*C/(n+2))*p⁻¹^(n+2)) ∧
    (∀ p : ℝ, 0 ≤ p → p ≤ 1 → ‖areaExteriorTensorTail F p‖ ≤ 2*(D+C/(n+2))) := by
  intro F C D
  have hPos : 0 ≤ areaExteriorRadialCost f n := by
    unfold areaExteriorRadialCost
    exact add_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => norm_nonneg _)
      (mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _))
  have hC : 0 ≤ C := mul_nonneg (by positivity) hPos
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (integral_nonneg fun _ => abs_nonneg _)
  have hP : Continuous (areaExteriorZonal l) := Complex.continuous_ofReal.comp (legendre_smooth l).continuous
  have h := areaExteriorTensorTail_prices (exteriorAngularRay_stronglyMeasurable hf hP)
    hC hD (show 0 < n+2 by omega) ?_ ?_
  · simpa only [Nat.cast_add, Nat.cast_ofNat] using h
  · intro p hp
    have hp₀ := zero_lt_one.trans_le hp
    have hEst := exteriorAngularRay_legendre_decay hf hc hs hp₀.ne' n l hMom
    rw [abs_of_pos hp₀] at hEst
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hp₀ _), mul_comm]
    exact hEst
  · intro p hp _
    exact (((exteriorAngularRay_legendre_low hf hc p l).2 hl).trans_eq (by
      rw [abs_of_pos hp]
      dsimp [D]
      ring))

end QG.Scalar.Laboratory
