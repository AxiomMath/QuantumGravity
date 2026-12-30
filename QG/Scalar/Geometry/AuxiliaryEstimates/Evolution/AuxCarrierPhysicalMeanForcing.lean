import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierOrderTenCompressedMean
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedMeanSource
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Unshifted envelope coordinates for the physical mean of the exact
uncompressed carrier forcing. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval InnerProductSpace

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private evalMode_change_carrier from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierCharacteristicReadout
open private contDiff_one_carrierMeanReadout from
  QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanSourceBudget

private theorem periodic_evalMode (q : ℝ) (f : ModeDensity) (x : Space3) :
    Function.Periodic (fun θ => evalMode q f θ x) (2 * Real.pi) := by
  intro θ
  unfold evalMode
  apply congrArg ((auxFourierNormalization : ℂ) * ·)
  apply tsum_congr
  intro l
  rw [auxFourierMode_eq_phase_mul, auxFourierMode_eq_phase_mul]
  congr 1
  have hθ : (l : ℝ) * (θ + 2 * Real.pi + q * x 2) =
      (l : ℝ) * (θ + q * x 2) + (l : ℝ) * (2 * Real.pi) := by ring
  rw [hθ]
  unfold cis
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]
  have hper : Complex.I * ↑((l : ℝ) * (2 * Real.pi)) =
      (l : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  rw [hper, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem carrierPhaseMean_translate {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (q : ℝ) :
    carrierPhaseMean (2 * Real.pi) (fun θ => f (θ + q)) =
      carrierPhaseMean (2 * Real.pi) f := by
  unfold carrierPhaseMean
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) q]
  exact congrArg (· / (2 * Real.pi)) (hper.intervalIntegral_add_eq q 0 |>.trans (by simp))

/-- Evaluate at zero carrier in the envelope coordinates and retain the
lifted derivatives from the original physical carrier on the right. -/
theorem carrierMeanReadout_reachedFlatForcing_unshifted_eq {c : Constants}
    (P : ReducedTaylorData c) (s n : ℕ) (Q : ℝ) (x : Space3)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
    (z : ℝ → ReducedComponent → ℝ) (w : ℝ → ReducedRate → ℝ) (m : ℝ → Axis → Index → ℝ)
    (ha : P.Fits s (configurationSources s n a u))
    (hz : ∀ θ i, z θ ∈ eball (0 : ReducedComponent → ℝ) (P.radius i))
    (hval : ∀ θ k, evalMode 0 (sourceDensity s (configurationSources s n a u k)) θ x = (z θ k : ℂ))
    (hrate : ∀ θ k, evalMode 0 (intersectionDensity s (sourceRate s n u k)) θ x = (w θ k : ℂ))
    (hderiv : ∀ θ i b, evalMode 0 (intersectionDensity s (sourceRateDerivative s n Q u i (b,j))) θ x =
      (m θ i b : ℂ)) :
    let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
    let U := f - ∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ,j)))
    (carrierMeanReadout (fun l k => U (l,k)) x).re =
      carrierPhaseMean (2 * Real.pi) (fun θ => reducedFlatForcing c (z θ) j (w θ) (m θ)) := by
  let d := Q * x 2
  have hShift (f : ModeDensity) (θ : ℝ) : evalMode Q f θ x = evalMode 0 f (θ+d) x := by
    simpa only [d, zero_mul, add_zero, add_sub_cancel_right] using
      evalMode_change_carrier Q 0 (θ+d) x f
  have hzper : Function.Periodic z (2 * Real.pi) := by
    intro θ
    funext k
    exact Complex.ofReal_injective ((hval (θ + 2 * Real.pi) k).symm.trans
      ((periodic_evalMode 0 _ x θ).trans (hval θ k)))
  have hwper : Function.Periodic w (2 * Real.pi) := by
    intro θ
    funext k
    exact Complex.ofReal_injective ((hrate (θ + 2 * Real.pi) k).symm.trans
      ((periodic_evalMode 0 _ x θ).trans (hrate θ k)))
  have hmper : Function.Periodic m (2 * Real.pi) := by
    intro θ
    funext i b
    exact Complex.ofReal_injective ((hderiv (θ + 2 * Real.pi) i b).symm.trans
      ((periodic_evalMode 0 _ x θ).trans (hderiv θ i b)))
  have hp : Function.Periodic (fun θ => reducedFlatForcing c (z θ) j (w θ) (m θ))
      (2 * Real.pi) := by
    intro θ
    change reducedFlatForcing c (z (θ + 2 * Real.pi)) j (w (θ + 2 * Real.pi)) (m (θ + 2 * Real.pi)) =
      reducedFlatForcing c (z θ) j (w θ) (m θ)
    rw [hzper θ, hwper θ, hmper θ]
  exact (carrierMeanReadout_reachedFlatForcing_eq P s n Q x a u j
    (fun θ => z (θ+d)) (fun θ => w (θ+d)) (fun θ => m (θ+d)) ha (fun θ => hz (θ+d))
    (fun θ k => (hShift _ θ).trans (hval (θ+d) k))
    (fun θ k => (hShift _ θ).trans (hrate (θ+d) k))
    (fun θ i b => (hShift _ θ).trans (hderiv (θ+d) i b))).trans (carrierPhaseMean_translate hp d)

/-- In the unshifted readout, the angular integration by parts retains
the correction to the configuration gradient from its unprojected
entrance. The corrected ordinary gradient is supplied in `xz`. -/
theorem carrierMeanReadout_reachedFlatForcing_integrated_eq {c : Constants}
    (P : ReducedTaylorData c) (s n : ℕ) (Q : ℝ) (x : Space3)
    (a : ReducedComponent → HarmonicLp 1) (u : CylinderReducedState) (j : ReducedComponent)
    (z dz xz : ℝ → ReducedComponent → ℝ) (w : ℝ → ReducedRate → ℝ)
    (m : ℝ → Axis → Index → ℝ) (dw : ℝ → Index → ℝ)
    (ha : P.Fits s (configurationSources s n a u))
    (hz : ∀ θ i, z θ ∈ eball (0 : ReducedComponent → ℝ) (P.radius i))
    (hval : ∀ θ k, evalMode 0 (sourceDensity s (configurationSources s n a u k)) θ x = (z θ k : ℂ))
    (hrate : ∀ θ k, evalMode 0 (intersectionDensity s (sourceRate s n u k)) θ x = (w θ k : ℂ))
    (hderiv : ∀ θ i b, evalMode 0 (intersectionDensity s (sourceRateDerivative s n Q u i (b,j))) θ x =
      ((m θ i b + if i = 2 then Q * dw θ b else 0 : ℝ) : ℂ))
    (hzθ : ∀ θ, HasDerivAt z (dz θ) θ)
    (hwθ : ∀ θ b, HasDerivAt (fun φ => w φ (b,j)) (dw θ b) θ)
    (hcompat : ∀ θ k, Q * dz θ k = w θ (((2 : Axis).succ),k) - xz θ k)
    (hDiff : ∀ θ b, DifferentiableAt ℝ (fun y => reducedPrincipalPerturbation y 2 b) (z θ))
    (hD : ∀ b, Continuous (fun θ => fderiv ℝ (fun y => reducedPrincipalPerturbation y 2 b) (z θ) (dz θ)))
    (hDw : ∀ b, Continuous (fun θ => dw θ b))
    (hBase : Continuous (fun θ => reducedFlatForcing c (z θ) j (w θ) (m θ))) :
    let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
    let U := f - ∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ,j)))
    (carrierMeanReadout (fun l k => U (l,k)) x).re =
      carrierPhaseMean (2 * Real.pi) (fun θ => reducedMeanForcingDensity c (z θ) j (w θ) (m θ) (xz θ)) := by
  have hzper : Function.Periodic z (2 * Real.pi) := by
    intro θ
    funext k
    exact Complex.ofReal_injective ((hval (θ + 2 * Real.pi) k).symm.trans
      ((periodic_evalMode 0 _ x θ).trans (hval θ k)))
  have hwper : Function.Periodic w (2 * Real.pi) := by
    intro θ
    funext k
    exact Complex.ofReal_injective ((hrate (θ + 2 * Real.pi) k).symm.trans
      ((periodic_evalMode 0 _ x θ).trans (hrate θ k)))
  exact (carrierMeanReadout_reachedFlatForcing_unshifted_eq P s n Q x a u j z w _ ha hz
    hval hrate hderiv).trans
    (carrierPhaseMean_reducedFlatForcing c j (2 * Real.pi) Q z dz xz w m dw hzper hwper
      hzθ hwθ hcompat hDiff (fun b => (hD b).intervalIntegrable _ _)
      (fun b => (hDw b).intervalIntegrable _ _) (hBase.intervalIntegrable _ _))

/-- The pointwise value and ordinary directional derivative prices for
the angularly integrated physical density give the required value and
operator-norm estimates on the actual uncompressed mean forcing. -/
theorem carrierMeanReadout_value_and_gradient_of_density {U : CylinderL2} (x : Space3)
    (hU : eLpNorm (cylinderWeightedMode 4 (fun l k => U (l,k))) 2 phaseFrequencyMeasure < ∞)
    (F : Space3 × ℝ → ℝ) (D : Axis → ℝ × ℝ → ℝ) (hF : Continuous F)
    (hD : ∀ i, Continuous (D i))
    (hmean : ∀ y, (carrierMeanReadout (fun l k => U (l,k)) y).re =
      carrierPhaseMean (2 * Real.pi) (fun θ => F (y, θ)))
    (hDer : ∀ i r θ, HasDerivAt (fun q => F (x + q • axis i, θ)) (D i (r, θ)) r)
    {μ C W : ℝ} (hμ : 0 ≤ μ) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hM : ∀ θ, |F (x, θ)| ≤ C * (μ ^ 2 + μ * W))
    (hN : ∀ i θ, |D i (0, θ)| ≤ C * (μ ^ 2 + μ * W)) :
    |(carrierMeanReadout (fun l k => U (l,k)) x).re| ≤ (3*C) * (μ ^ 2 + μ * W) ∧
      ‖fderiv ℝ (fun y => (carrierMeanReadout (fun l k => U (l,k)) y).re) x‖ ≤
        (3*C) * (μ ^ 2 + μ * W) := by
  let f : ModeDensity := fun l k => U (l,k)
  have hm (l : ℤ) : Measurable (f l) :=
    (Lp.stronglyMeasurable U).measurable.comp (measurable_const.prodMk measurable_id)
  have h₂ := (developedSource_prices_finite_of_cylinderL2 2 hm hU).1
  have h₁ := (modeSourceNorm_order_mono (by decide : 1 ≤ 2) 1 f).trans_lt h₂
  have hf := Complex.reCLM.differentiableAt.comp x
    ((contDiff_one_carrierMeanReadout hm h₁).differentiable one_ne_zero x)
  have h := carrierPhaseMean_value_and_gradient_le (by positivity : 0 < 2 * Real.pi) x
    (fun y => (carrierMeanReadout f y).re) hf F D hF hD hmean hDer
    (fun θ _ => hM θ) (fun i θ _ => hN i θ)
  have hPrice : 0 ≤ μ ^ 2 + μ * W := by positivity
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (by linarith) hPrice),
    by simpa only [mul_assoc] using h.2⟩

end QG.Scalar.Geometry.AuxiliaryPrice
