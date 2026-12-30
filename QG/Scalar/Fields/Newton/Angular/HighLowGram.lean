import QG.Scalar.Fields.Newton.Angular.HighLowDensity
import QG.Scalar.Fields.Newton.Angular.HighGramWeak

/-! The weighted removal Gram retains the same weak local envelope. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open private weakNorm weakNorm_nonneg
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private gramDensity_weak from QG.Scalar.Fields.Newton.Angular.HighGramWeak

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- The Cartesian derivatives of the weighted removal Gram cost the
fourth power of the weak radius and the corresponding inverse width. -/
theorem high_low_gram :
    ∃ C : ℝ, 0 < C ∧ ∀ {θ θ' : Space3 → ℝ} {ℓ R : ℝ}
      (L : TrialEinsteinCenterOperators trialPositionBump θ θ' ℓ R),
      1 ≤ ℓ → Measurable θ → (∀ k, θ k ∈ Icc 0 1) →
      (∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0) →
      Measurable θ' → (∀ k, θ' k ∈ Icc 0 1) →
      ∀ {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)
        {y : Amp} {d : ℝ}, X 2 y → 0 < d → weakNorm (newtonPoint y) ≤ d →
        let f := fun b => newtonGramDensity hw hwC (L.localize b (newtonPoint y))
        let B := C * M * d ^ 4
        Differentiable ℝ f ∧ Differentiable ℝ (fderiv ℝ f) ∧
          (∀ b, |f b| ≤ B ∧ ‖fderiv ℝ f b‖ ≤ B * ℓ⁻¹ ∧
            ‖fderiv ℝ (fderiv ℝ f) b‖ ≤ B * (ℓ⁻¹)^2) ∧
          ∀ b, |f b| ≤ B / d * weakNorm (L.localize b (newtonPoint y)) := by
  obtain ⟨K, hK, hWindow⟩ := high_low_window
  have hK₀ := zero_lt_one.trans_le hK
  refine ⟨(1 + K + K ^ 2) * 12, by positivity, ?_⟩
  intro θ θ' ℓ R L hℓ hθ hθ₁ hθR hθ' hθ'₁ w M hw hwC y d hy hd hz
  obtain ⟨q₁, q₂, hq₁, hq₂, hQ⟩ := hWindow L hℓ hθ hθ₁ hθR hθ' hθ'₁ hy
  let q (b : Space3) := L.localize b (newtonPoint y)
  let f := newtonGramDensity hw hwC
  have hM : 0 ≤ M := (abs_nonneg _).trans (hwC 0)
  have hLoc (b : Space3) : weakNorm (q b) ≤ d := (hQ b).2.1.trans hz
  have hPhase (b : Space3) := gramDensity_weak hw hwC (q b) (hLoc b)
  have hVal (b : Space3) : |f (q b)| ≤ (12 * M) * d ^ 3 * weakNorm (q b) := by
    have h := (gramDensity_weak hw hwC (q b) le_rfl).1
    rw [pow_succ] at h
    calc
      _ ≤ M * (weakNorm (q b) ^ 3 * weakNorm (q b)) := h
      _ ≤ M * (d ^ 3 * weakNorm (q b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (weakNorm_nonneg _) (hLoc b) 3) (weakNorm_nonneg _)) hM
      _ ≤ (12 * M) * (d ^ 3 * weakNorm (q b)) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hM (by norm_num))
          (mul_nonneg (pow_nonneg hd.le _) (weakNorm_nonneg _))
      _ = _ := by ring
  have hFirst (b : Space3) (v : E) :
      |fderiv ℝ f (q b) v| ≤ 12 * M * d ^ 3 * weakNorm v := by
    rw [show fderiv ℝ f (q b) = _ from (newtonGramDensity_hasFDerivAt hw hwC (q b)).fderiv]
    refine ((hPhase b).2.1 v).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 12) hM) (pow_nonneg hd.le _))
      (weakNorm_nonneg _)
  have h₁ (b v : Space3) : weakNorm (q₁ b v) ≤ K * d * ℓ⁻¹ * ‖v‖ :=
    ((hQ b).2.2.1 v).trans (by gcongr)
  have h₂ (b v w : Space3) : weakNorm (q₂ b v w) ≤ K * d * (ℓ⁻¹)^2 * ‖v‖ * ‖w‖ :=
    ((hQ b).2.2.2 v w).trans (by gcongr)
  have result := high_low_position hK hd (P := 12 * M) (by positivity) hℓ f
    (fun p => (newtonGramDensity_hasFDerivAt hw hwC p).differentiableAt)
    (fun p => (newtonGramDensity_fderiv_hasFDerivAt hw hwC p).differentiableAt)
    q q₁ q₂ hq₁ hq₂ hLoc h₁ h₂ hVal hFirst (fun b => (hPhase b).2.2)
  simpa only [q, f, mul_assoc] using result

end QG.Scalar.Fields
