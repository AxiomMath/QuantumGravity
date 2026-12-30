import QG.Scalar.Laboratory.Newton.Flow.NewtonDilatedLow
import QG.Scalar.Laboratory.Newton.Flow.NewtonLowSlope

/-! Uniform low-direction bounds after physical rescaling of the energy. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Geometry.Dirichlet
open QG.Scalar.Geometry (dilatedEnergy)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

/-- Pull the low-slope test back through physical phase dilation and the
inverse energy prefactor, uniformly for ratios in the given positive interval. -/
theorem newton_low_rescale {K S R : ℝ} (hK : 0 ≤ K) (hS : 1 ≤ S) (hR : 0 ≤ R) :
    ∃ C ≥ (0:ℝ), ∀ {t s : ℝ} (hs : 1 ≤ s), s ≤ S →
      let D := newtonPhaseDilation (zero_lt_one.trans_le hs)
      ∀ {f : ↥freeSpace → ℝ},
      (∀ {u : ℝ}, u ∈ Ioc (0:ℝ) 1 → ∀ {y v : Amp}, X 2 y →
        Amplitude (weightAmp newtonInverseFrequency y) →
        X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) →
      ‖newtonPoint y‖ ≤ t →
        NewtonLowSlope (newtonPoint y) (newtonPoint v) f (K * newtonLowPrice u y v)) →
      ∀ {u : ℝ}, u ∈ Ioc (0:ℝ) 1 → ∀ {y v : Amp}, X 2 y →
        Amplitude (weightAmp newtonInverseFrequency y) →
        X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) →
      ‖D (newtonPoint y)‖ ≤ t → normAmp (weightAmp newtonInverseFrequency y) ≤ R →
      |fderiv ℝ (fun z => s⁻¹ * f (D z)) (newtonPoint y) (newtonPoint v)| ≤
        C * Real.sqrt u * normAmp v := by
  have hS₀ : 0 ≤ S := zero_le_one.trans hS
  let C := K * (1 + S * Real.sqrt S * R) * Real.sqrt S
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro t s hs hsS D f hSlope u hu y v hy hw hv hsup hBall hBudget
  let Y := dilatedEnergy s y
  let V := dilatedEnergy s v
  obtain ⟨hY, hYW, hV, hVsup, hYD, hVD, hYNorm, hVNorm⟩ :=
    newton_dilated_low hs hu.1 hy hw hv hsup
  change newtonPoint Y = D (newtonPoint y) at hYD
  change newtonPoint V = D (newtonPoint v) at hVD
  have hYBall : ‖newtonPoint Y‖ ≤ t := by rwa [hYD]
  have hLow : NewtonLowSlope (D (newtonPoint y)) (D (newtonPoint v)) f
      (K * newtonLowPrice u Y V) := by
    rw [← hYD, ← hVD]
    exact hSlope hu hY hYW hV hVsup hYBall
  have hPull : HasFDerivAt (fun z => s⁻¹ * f (D z))
      (s⁻¹ • (fderiv ℝ f (D (newtonPoint y))).comp D) (newtonPoint y) :=
    (hLow.1.hasFDerivAt.comp (newtonPoint y) D.hasFDerivAt).const_mul _
  have hInv₀ : 0 ≤ s⁻¹ := inv_nonneg.mpr (zero_le_one.trans hs)
  have hInv₁ : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs
  rw [hPull.fderiv, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, abs_mul, abs_of_nonneg hInv₀]
  refine (mul_le_of_le_one_left (abs_nonneg _) hInv₁).trans (hLow.2.trans ?_)
  have hSqrt : Real.sqrt s ≤ Real.sqrt S := Real.sqrt_le_sqrt hsS
  have hYPrice : normAmp (weightAmp newtonInverseFrequency Y) ≤ S * Real.sqrt S * R := by
    change normAmp (weightAmp newtonInverseFrequency Y) =
      s * Real.sqrt s * normAmp (weightAmp newtonInverseFrequency y) at hYNorm
    rw [hYNorm]
    exact mul_le_mul (mul_le_mul hsS hSqrt (Real.sqrt_nonneg _) hS₀)
      hBudget (Real.sqrt_nonneg _) (mul_nonneg hS₀ (Real.sqrt_nonneg _))
  have hVPrice : normAmp V ≤ Real.sqrt S * normAmp v :=
    hVNorm.trans_le (mul_le_mul_of_nonneg_right hSqrt (Real.sqrt_nonneg _))
  calc
    _ ≤ K * ((1 + S * Real.sqrt S * R) * Real.sqrt u * (Real.sqrt S * normAmp v)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_right (add_le_add le_rfl hYPrice) (Real.sqrt_nonneg _))
        hVPrice (Real.sqrt_nonneg _) (by positivity)) hK
    _ = _ := by dsimp only [C]; ring

end QG.Scalar.Laboratory
