import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialTrajectory

/-! Signed longitudinal transport for a pair of cutoff columns, before
choosing which commuting operator is applied to the reached columns. -/

noncomputable section
open MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private intervalIntegrable_of_hasDeriv_of_continuous_majorant from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierSpatialTrajectory

set_option maxRecDepth 3500
set_option maxHeartbeats 1800000

/-- The two signed rows bound the cutoff columns when their joint scalar
source is uniformly (O(μ)). The input columns may include derivatives
with any bounded Fourier multiplier commuting with the longitudinal lift. -/
theorem abs_cutoffCharacteristic_columns_le
    (n : ℕ) (Q θ : ℝ) (x : Space3) (v g vdot : ℝ → CylinderL2)
    (z : ℝ → Space3 × ℝ → ReducedComponent → ℝ) (R : ℝ → Space3 × ℝ → ℝ)
    (γ β' : Bool → ℝ → ℝ) {μ C₀ C₁ K T t : ℝ}
    (hμ : 0 ≤ μ) (hQ : 0 ≤ Q) (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K) (ht : |t| ≤ T)
    (hGap : (1 / 2 : ℝ) ≤ reducedLongitudinalGradientCoeff (z t (x,θ)))
    (hCoeff : |reducedLongitudinalEigenvalue true (z t (x,θ)) -
      reducedLongitudinalVelocityCoeff (z t (x,θ))| ≤ K)
    (hEnd : ∀ σ, γ σ t = 0)
    (hv : ∀ τ ∈ uIcc 0 t, HasDerivWithinAt v (vdot τ) (uIcc 0 t) τ)
    (hg : ∀ τ ∈ uIcc 0 t, HasDerivWithinAt g (cylinderCutDerivative Q n 2 (v τ)) (uIcc 0 t) τ)
    (hV : ∀ τ ∈ uIcc 0 t, ∀ p : Space3 × ℝ,
      let L := cylinderCutDerivative Q n 2
      (cylinderCutReadout n 0 p.2 p.1 (vdot τ)).re =
        reducedLongitudinalVelocityCoeff (z τ p) * (cylinderCutReadout n 0 p.2 p.1 (L (v τ))).re +
        reducedLongitudinalGradientCoeff (z τ p) * (cylinderCutReadout n 0 p.2 p.1 (L (g τ))).re +
        R τ p) :
    let p σ τ := (x + γ σ τ • axis 2, θ + Q * γ σ τ)
    let Z σ τ := z τ (p σ τ)
    let G σ τ := (cylinderCutReadout n 0 (p σ τ).2 (p σ τ).1 (g τ)).re
    let V σ τ := (cylinderCutReadout n 0 (p σ τ).2 (p σ τ).1 (v τ)).re
    (∀ σ τ, τ ∈ uIcc 0 t → 0 ≤ reducedLongitudinalGradientCoeff (Z σ τ)) →
    (∀ σ τ, τ ∈ uIcc 0 t → HasDerivWithinAt (γ σ)
      (-reducedLongitudinalEigenvalue σ (Z σ τ)) (uIcc 0 t) τ) →
    (∀ σ τ, τ ∈ uIcc 0 t → HasDerivWithinAt (fun y =>
      reducedLongitudinalEigenvalue σ (Z σ y) - reducedLongitudinalVelocityCoeff (Z σ y))
      (β' σ τ) (uIcc 0 t) τ) →
    (∀ σ τ, τ ∈ uIcc 0 t → |R τ (p σ τ) + β' σ τ * G σ τ| ≤ C₁ * μ) →
    (∀ σ, |reducedLongitudinalRow σ (Z σ 0) (V σ 0) (G σ 0)| ≤ C₀ * μ) →
    let U := (C₀ + C₁ * T) * μ
    |(cylinderCutReadout n 0 θ x (v t)).re| ≤ (1 + 2 * K) * U ∧
      |(cylinderCutReadout n 0 θ x (g t)).re| ≤ 2 * U := by
  intro p Z G V hZ hγ hβ hPrice hEntry U
  let L := cylinderCutDerivative Q n 2
  let Lv σ τ := (cylinderCutReadout n 0 (p σ τ).2 (p σ τ).1 (L (v τ))).re
  let Lg σ τ := (cylinderCutReadout n 0 (p σ τ).2 (p σ τ).1 (L (g τ))).re
  have hVpath σ τ (hτ : τ ∈ uIcc 0 t) : HasDerivWithinAt (V σ)
      ((reducedLongitudinalVelocityCoeff (Z σ τ) - reducedLongitudinalEigenvalue σ (Z σ τ)) * Lv σ τ +
        reducedLongitudinalGradientCoeff (Z σ τ) * Lg σ τ + R τ (p σ τ)) (uIcc 0 t) τ := by
    have hD := hasDerivWithinAt_cylinderCutReadout_lifted_longitudinal n Q θ x
      (hv τ hτ) (hγ σ τ hτ)
    change HasDerivWithinAt (V σ)
      ((cylinderCutReadout n 0 (p σ τ).2 (p σ τ).1 (vdot τ)).re +
        (-reducedLongitudinalEigenvalue σ (Z σ τ)) * Lv σ τ) (uIcc 0 t) τ at hD
    convert hD using 1
    rw [hV τ hτ (p σ τ)]
    change _ = reducedLongitudinalVelocityCoeff (Z σ τ) * Lv σ τ +
      reducedLongitudinalGradientCoeff (Z σ τ) * Lg σ τ + R τ (p σ τ) +
      (-reducedLongitudinalEigenvalue σ (Z σ τ)) * Lv σ τ
    ring
  have hGpath σ τ (hτ : τ ∈ uIcc 0 t) : HasDerivWithinAt (G σ)
      (Lv σ τ - reducedLongitudinalEigenvalue σ (Z σ τ) * Lg σ τ) (uIcc 0 t) τ := by
    simpa only [sub_eq_add_neg, neg_mul] using
      hasDerivWithinAt_cylinderCutReadout_lifted_longitudinal n Q θ x (hg τ hτ) (hγ σ τ hτ)
  have he σ : p σ t = (x,θ) := by simp [p,hEnd]
  have hSrc σ : IntervalIntegrable (fun τ => R τ (p σ τ) + β' σ τ * G σ τ) volume 0 t := by
    let H τ := reducedLongitudinalRow σ (Z σ τ) (V σ τ) (G σ τ)
    have hc : ContinuousOn H (uIcc 0 t) := fun τ hτ => (hVpath σ τ hτ).continuousWithinAt.add
      ((hβ σ τ hτ).continuousWithinAt.mul (hGpath σ τ hτ).continuousWithinAt)
    have hD τ (hτ : τ ∈ Ioo (min 0 t) (max 0 t)) :
        HasDerivAt H (R τ (p σ τ) + β' σ τ * G σ τ) τ := by
      have hi : τ ∈ uIcc 0 t := Ioo_subset_Icc_self hτ
      have hn : uIcc 0 t ∈ 𝓝 τ := Icc_mem_nhds hτ.1 hτ.2
      exact hasDerivAt_reducedLongitudinalRow_along σ (Z σ) (V σ) (G σ) τ _ _ _ _
        (hZ σ τ hi) ((hβ σ τ hi).hasDerivAt hn) ((hVpath σ τ hi).hasDerivAt hn)
        ((hGpath σ τ hi).hasDerivAt hn)
    exact intervalIntegrable_of_hasDeriv_of_continuous_majorant hc hD continuousOn_const (hPrice σ)
  have hZE : Z false t = Z true t := by simp only [Z,he]
  have hVE : V false t = V true t := by simp only [V,he]
  have hGE : G false t = G true t := by simp only [G,he]
  have hh := abs_reducedSpatialCharacteristic_columns_le Z V G Lv Lg
    (fun σ τ => R τ (p σ τ)) β' (fun _ => 0) hμ hQ hC₁ hK ht
    (intervalIntegrable_const (c := (0 : ℝ))) (C₂ := 0) hZE hVE hGE
    (by simpa only [Z,he] using hGap) (by simpa only [Z,he] using hCoeff)
    hZ hβ hVpath hGpath hSrc (by simpa only [zero_mul,add_zero] using hPrice) hEntry
  simpa only [V,G,he,zero_mul,add_zero] using hh

end QG.Scalar.Geometry.AuxiliaryPrice
