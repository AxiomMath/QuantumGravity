import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialCharacteristicBudget
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialCharacteristicRows

/-! The signed two-row estimate applied to the actual cutoff columns. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

private theorem intervalIntegrable_of_hasDeriv_of_continuous_majorant
    {F A M : ℝ → ℝ} {t : ℝ} (hc : ContinuousOn F (uIcc 0 t))
    (hD : ∀ r ∈ Ioo (min 0 t) (max 0 t), HasDerivAt F (A r) r)
    (hM : ContinuousOn M (uIcc 0 t)) (hB : ∀ r ∈ uIcc 0 t, |A r| ≤ M r) :
    IntervalIntegrable A volume 0 t := by
  obtain ⟨K,hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn hM
  have hA (r : ℝ) (hr : r ∈ Ioo (min 0 t) (max 0 t)) : 0 ≤ A r + K := by
    have hs : r ∈ uIcc 0 t := Ioo_subset_Icc_self hr
    have hBound : |A r| ≤ K := (hB r hs).trans ((le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using hK r hs))
    exact (neg_le_iff_add_nonneg).mp ((abs_le.mp hBound).1)
  have hJ := intervalIntegral.intervalIntegrable_deriv_of_nonneg
    (hc.add (continuous_const.mul continuous_id).continuousOn)
    (fun r hr => (hD r hr).fun_add ((hasDerivAt_id' r).const_mul K)) (by simpa only [mul_one] using hA)
  simpa only [mul_one, add_sub_cancel_right] using hJ.sub (intervalIntegrable_const (c := K))

theorem abs_cutoffSpatialCharacteristic_columns_le
    (n : ℕ) (Q θ : ℝ) (x : Space3) (i : Axis)
    (v g vdot : ℝ → CylinderL2) (z : ℝ → Space3 × ℝ → ReducedComponent → ℝ)
    (R : ℝ → Space3 × ℝ → ℝ) (B : ℝ → ℝ) (γ β' : Bool → ℝ → ℝ)
    {μ C₀ C₁ C₂ K T t : ℝ}
    (hμ : 0 ≤ μ) (hQ : 0 ≤ Q) (h₁ : 0 ≤ C₁) (hK : 0 ≤ K) (ht : |t| ≤ T)
    (hB : ContinuousOn B (uIcc 0 t))
    (hGap : (1 / 2 : ℝ) ≤ reducedLongitudinalGradientCoeff (z t (x,θ)))
    (hCoeff : |reducedLongitudinalEigenvalue true (z t (x,θ)) -
      reducedLongitudinalVelocityCoeff (z t (x,θ))| ≤ K)
    (hEnd : ∀ σ, γ σ t = 0)
    (hv : ∀ τ ∈ uIcc 0 t, HasDerivAt v (vdot τ) τ)
    (hg : ∀ τ ∈ uIcc 0 t, HasDerivWithinAt g (cylinderCutDerivative Q n 2 (v τ)) (uIcc 0 t) τ)
    (hV : ∀ τ ∈ uIcc 0 t, ∀ p : Space3 × ℝ,
      let D := cylinderCutDerivative 0 n i
      let L := cylinderCutDerivative Q n 2
      HasDerivAt (fun y => (cylinderCutReadout n 0 p.2 p.1 (D (v y))).re)
        (reducedLongitudinalVelocityCoeff (z τ p) * (cylinderCutReadout n 0 p.2 p.1 (L (D (v τ)))).re +
         reducedLongitudinalGradientCoeff (z τ p) * (cylinderCutReadout n 0 p.2 p.1 (L (D (g τ)))).re +
         R τ p) τ) :
    let p σ τ := (x + γ σ τ • axis 2, θ + Q * γ σ τ)
    let Z σ τ := z τ (p σ τ)
    let D := cylinderCutDerivative 0 n i
    let Dg σ τ := (cylinderCutReadout n 0 (p σ τ).2 (p σ τ).1 (D (g τ))).re
    let Dv σ τ := (cylinderCutReadout n 0 (p σ τ).2 (p σ τ).1 (D (v τ))).re
    (∀ σ τ, τ ∈ uIcc 0 t → 0 ≤ reducedLongitudinalGradientCoeff (Z σ τ)) →
    (∀ σ τ, τ ∈ uIcc 0 t → HasDerivWithinAt (γ σ)
      (-reducedLongitudinalEigenvalue σ (Z σ τ)) (uIcc 0 t) τ) →
    (∀ σ τ, τ ∈ uIcc 0 t → HasDerivWithinAt (fun y =>
      reducedLongitudinalEigenvalue σ (Z σ y) - reducedLongitudinalVelocityCoeff (Z σ y))
      (β' σ τ) (uIcc 0 t) τ) →
    (∀ σ τ, τ ∈ uIcc 0 t →
      |R τ (p σ τ) + β' σ τ * Dg σ τ| ≤ C₁ * μ + C₂ * Q * μ * B τ) →
    (∀ σ, |reducedLongitudinalRow σ (Z σ 0) (Dv σ 0) (Dg σ 0)| ≤ C₀ * μ) →
    let U := (C₀ + C₁ * T) * μ + C₂ * Q * μ * ∫ τ in Ι 0 t, B τ
    |(cylinderCutReadout n 0 θ x (D (v t))).re| ≤ (1 + 2 * K) * U ∧
      |(cylinderCutReadout n 0 θ x (D (g t))).re| ≤ 2 * U := by
  intro p Z D Dg Dv hZ hγ hβ hPrice hEntry U
  let L := cylinderCutDerivative Q n 2
  let Lv σ τ := (cylinderCutReadout n 0 (p σ τ).2 (p σ τ).1 (L (D (v τ)))).re
  let Lg σ τ := (cylinderCutReadout n 0 (p σ τ).2 (p σ τ).1 (L (D (g τ)))).re
  have hVpath σ τ (hτ : τ ∈ uIcc 0 t) : HasDerivWithinAt (Dv σ)
      ((reducedLongitudinalVelocityCoeff (Z σ τ) - reducedLongitudinalEigenvalue σ (Z σ τ)) * Lv σ τ +
        reducedLongitudinalGradientCoeff (Z σ τ) * Lg σ τ + R τ (p σ τ)) (uIcc 0 t) τ := by
    simpa only [sub_eq_add_neg, Function.comp_apply, Z, p, Dv, Lv, Lg] using hasDerivWithinAt_spatialVelocity_liftedPath n Q θ x i
      (reducedLongitudinalVelocityCoeff ∘ z τ) (reducedLongitudinalGradientCoeff ∘ z τ) (R τ)
      (hv τ hτ) (hγ σ τ hτ) (hV τ hτ)
  have hGpath σ τ (hτ : τ ∈ uIcc 0 t) : HasDerivWithinAt (Dg σ)
      (Lv σ τ - reducedLongitudinalEigenvalue σ (Z σ τ) * Lg σ τ) (uIcc 0 t) τ := by
    simpa only [sub_eq_add_neg, neg_mul] using
      hasDerivWithinAt_spatialGradient_liftedPath n Q θ x i (hg τ hτ) (hγ σ τ hτ)
  have he σ : p σ t = (x,θ) := by simp [p,hEnd]
  have hSrc σ : IntervalIntegrable (fun τ => R τ (p σ τ) + β' σ τ * Dg σ τ) volume 0 t := by
    let F τ := reducedLongitudinalRow σ (Z σ τ) (Dv σ τ) (Dg σ τ)
    have hc : ContinuousOn F (uIcc 0 t) := fun τ hτ => (hVpath σ τ hτ).continuousWithinAt.add
      ((hβ σ τ hτ).continuousWithinAt.mul (hGpath σ τ hτ).continuousWithinAt)
    have hD τ (hτ : τ ∈ Ioo (min 0 t) (max 0 t)) :
        HasDerivAt F (R τ (p σ τ) + β' σ τ * Dg σ τ) τ := by
      have hi : τ ∈ uIcc 0 t := Ioo_subset_Icc_self hτ
      have hn : uIcc 0 t ∈ 𝓝 τ := Icc_mem_nhds hτ.1 hτ.2
      exact hasDerivAt_reducedLongitudinalRow_along σ (Z σ) (Dv σ) (Dg σ) τ _ _ _ _
        (hZ σ τ hi) ((hβ σ τ hi).hasDerivAt hn) ((hVpath σ τ hi).hasDerivAt hn) ((hGpath σ τ hi).hasDerivAt hn)
    have hM : ContinuousOn (fun τ => C₁ * μ + C₂ * Q * μ * B τ) (uIcc 0 t) :=
      continuousOn_const.add (continuousOn_const.mul hB)
    exact intervalIntegrable_of_hasDeriv_of_continuous_majorant hc hD hM (hPrice σ)
  have hZE : Z false t = Z true t := by simp only [Z,he]
  have hDvE : Dv false t = Dv true t := by simp only [Dv,he]
  have hDgE : Dg false t = Dg true t := by simp only [Dg,he]
  have hh := abs_reducedSpatialCharacteristic_columns_le Z Dv Dg Lv Lg
    (fun σ τ => R τ (p σ τ)) β' B hμ hQ h₁ hK ht hB.intervalIntegrable hZE hDvE hDgE
    (by simpa only [Z,he] using hGap) (by simpa only [Z,he] using hCoeff)
    hZ hβ hVpath hGpath hSrc hPrice hEntry
  simpa only [Dv,Dg,he] using hh

end QG.Scalar.Geometry.AuxiliaryPrice
