import QG.Scalar.Laboratory.Newton.Flow.NewtonMassLowIntegral
import QG.Scalar.Laboratory.Newton.Densities.NewtonScaledEdge
import QG.Scalar.Laboratory.Newton.Densities.NewtonDensityTest

/-! Uniform low test of the actual lower-edge center mass derivative. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open private weakNorm weakNorm_nonneg from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private edgeTaper_measurable edgePrimeTaper_measurable edgeTaper_zero
  from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private installed_mass_low from QG.Scalar.Laboratory.Newton.Flow.NewtonMassLowIntegral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- The lower-edge mass derivative gains the square root of the support radius
when tested in a low-frequency direction. -/
theorem newton_mass_low (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        (ℓ : ℝ) (hℓ : 0 < ℓ), 1 ≤ ℓ →
      let L := newtonEdgeOperators c F j hj hq ℓ hℓ
      ∀ {u : ℝ}, u ∈ Ioc (0:ℝ) 1 → ∀ {y v : Amp}, X 2 y →
        Amplitude (weightAmp newtonInverseFrequency y) →
        X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) →
      ‖newtonPoint y‖ ≤ r → ∀ {β : ℝ}, 0 ≤ β → β ≤ r →
        |fderiv ℝ (trialEinsteinCenterMass L c (j^4-2) β) (newtonPoint y) (newtonPoint v)| ≤
          C * (1 + normAmp (weightAmp newtonInverseFrequency y)) * Real.sqrt u * normAmp v := by
  obtain ⟨s, D, hs, hD, hDensity⟩ := newton_density_test c
  obtain ⟨r, E, hr, hr₁, hE, hEdge⟩ := newton_scaled_edge c hs
  obtain ⟨K, hK, hMass⟩ := installed_mass_low
  let B := max E D
  have hB : 0 ≤ B := (zero_le_one.trans hE).trans (le_max_left _ _)
  refine ⟨r, D + K * B, hr, add_pos_of_pos_of_nonneg hD (mul_nonneg hK.le hB), ?_⟩
  intro F j hj q hq ℓ hℓ hℓ₁ L u hu y v hy hyW hv hSupport hY β hβ hβr
  have hθ := edgeTaper_measurable c F j (q := q)
  have hθ₁ := fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k)
  have hθR := edgeTaper_zero c F j hj hq
  have hθ' := edgePrimeTaper_measurable c j (q := q)
  have hθ'₁ := fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k)
  obtain ⟨hWeak, hLocal, hDensityJet, _⟩ := hEdge F j hj hq ℓ hℓ hℓ₁ hy hY
  obtain ⟨hd₁, hd₂, hdJet⟩ := hDensityJet hβ hβr
  let Z := fun b => L.localize b (newtonPoint y)
  let d := fun b => trialEinsteinDensity c (j^4-2) β (Z b)
  let W := normAmp (weightAmp newtonInverseFrequency y)
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hdJet' (b : Space3) :
      |d b| ≤ B ∧ ‖fderiv ℝ d b‖ ≤ B * ℓ⁻¹ ∧
        ‖fderiv ℝ (fderiv ℝ d) b‖ ≤ B * (ℓ⁻¹)^2 := by
    obtain ⟨h₀, h₁, h₂⟩ := hdJet b
    exact ⟨h₀.trans (le_max_left _ _),
      h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hℓ.le)),
      h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩
  have hdLocal (b : Space3) := hDensity F j hj hq ℓ hℓ hℓ₁ hu hy hyW hv hSupport
    hβ (hβr.trans hr₁) b (hLocal b).2 (hLocal b).1
  have hBound := hMass L hℓ₁ hθ hθ₁ hθR hθ' hθ'₁ hB
    (mul_nonneg hD.le (by positivity : 0 ≤ 1 + W)) hu c (j^4-2) β hy hWeak hyW hv hSupport
    hd₁ hd₂ hdJet' (fun b => (hdLocal b).1.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (weakNorm_nonneg _)))
    (fun b => (hdLocal b).2)
  refine hBound.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  change D * (1 + W) + K * B * W ≤ (D + K * B) * (1 + W)
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
    (mul_nonneg hK.le hB))

end QG.Scalar.Laboratory
