import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeWindow
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterGradientStage

/-! The installed lower-edge physical gradient and the weak Hessian bound. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open Geometry.Dirichlet
open private positionBump_abs_le_one positionBump_compactSupport edgeTaper_measurable
  edgePrimeTaper_measurable edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private strongNorm_to_chart from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledGradientPullback
open private weakHilbert weakNorm weakNorm_nonneg from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8192

private theorem newton_edge_gradient_of_jets (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        (ℓ : ℝ) (hℓ : 0 < ℓ), 1 ≤ ℓ →
        let L := newtonEdgeOperators c F j hj hq ℓ hℓ
        ∀ (N : ℕ) {t β : ℝ} {y : Amp} (hy : X 2 y), TrialEinsteinWindowPositionJets L hy →
          0 ≤ β → β ≤ t → t ≤ r → ‖trialStrongPoint hy‖ ≤ t →
          let u := trialStrongPoint hy
          ∃ P : TrialEinsteinCenterPullback L,
            (∀ v, trialWeakPhasePair (trialEinsteinCenterGradient P c N β u) v =
              fderiv ℝ (trialEinsteinCenterMass L c N β) u v) ∧
            ‖trialEinsteinCenterGradient P c N β u‖ ≤ C * t ^ 6 ∧
            ∀ v w, |fderiv ℝ (fderiv ℝ (trialEinsteinCenterMass L c N β)) u v w| ≤
              C * t ^ 5 * weakNorm v * weakNorm w := by
  obtain ⟨K₁, r₁, C₁, hK₁, hr₁, hC₁, hGrad⟩ := trialEinsteinInstalledCenterGradient c
    (trialPositionBump_contDiff 4) positionBump_compactSupport positionBump_abs_le_one
  obtain ⟨K₂, r₂, C₂, hK₂, hr₂, _, hHess⟩ := trialEinsteinInstalledCenterHessian_bound c
    (trialPositionBump_contDiff 2) positionBump_compactSupport positionBump_abs_le_one
  let W := max 1 ‖weakHilbert‖
  let G := (‖phaseEquiv.toContinuousLinearMap‖ + 1) * C₁
  let H := C₂ * W ^ 5
  have hK₁_pos := zero_lt_one.trans_le hK₁
  have hW : 1 ≤ W := le_max_left _ _
  have hW_pos := zero_lt_one.trans_le hW
  have hK₂W_pos : 0 < K₂ * W := mul_pos (zero_lt_one.trans_le hK₂) hW_pos
  have hG : 0 < G := by dsimp [G]; positivity
  refine ⟨min (r₁ / K₁) (r₂ / (K₂ * W)), max G H,
    lt_min (div_pos hr₁ hK₁_pos) (div_pos hr₂ hK₂W_pos), hG.trans_le (le_max_left _ _), ?_⟩
  intro F j hj q hq ℓ hℓ hℓ₁ L N t β y hy J hβ hβt htr hx u
  have ht := hβ.trans hβt
  have hθ := edgeTaper_measurable c F j (q := q)
  have hθ₁ := fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k)
  have hθR := edgeTaper_zero c F j hj hq
  have hθ' := edgePrimeTaper_measurable c j (q := q)
  have hθ'₁ := fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k)
  have ht₁ : K₁ * t ≤ r₁ := by
    rw [mul_comm K₁, ← le_div_iff₀ hK₁_pos]
    exact htr.trans (min_le_left _ _)
  obtain ⟨P, _, hPair, hNorm, _⟩ :=
    hGrad L hℓ₁ hθ hθ₁ hθR hθ' hθ'₁ N hy J hβ hβt ht₁ hx
  have hChart : ‖trialEinsteinCenterGradient P c N β u‖ ≤ G * t ^ 6 := calc
    _ ≤ ‖phaseEquiv.toContinuousLinearMap‖ * _ := strongNorm_to_chart _
    _ ≤ (‖phaseEquiv.toContinuousLinearMap‖ + 1) * (C₁ * t ^ 6) :=
      mul_le_mul (le_add_of_nonneg_right zero_le_one) hNorm (norm_nonneg _) (by positivity)
    _ = _ := by
      dsimp only [G]
      rw [mul_assoc]
  refine ⟨P, hPair, hChart.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht _)), ?_⟩
  have htw : t ≤ W * t := le_mul_of_one_le_left ht hW
  have hxw : weakNorm u ≤ W * t := by
    exact (weakHilbert.le_opNorm u).trans
      (mul_le_mul (le_max_right _ _) hx (norm_nonneg _) hW_pos.le)
  have ht₂ : K₂ * (W * t) ≤ r₂ := by
    rw [← mul_assoc, mul_comm (K₂ * W), ← le_div_iff₀ hK₂W_pos]
    exact htr.trans (min_le_right _ _)
  intro v w
  calc
    _ ≤ C₂ * (W * t) ^ 5 * weakNorm v * weakNorm w :=
      hHess L hℓ₁ hθ hθ₁ hθR hθ' hθ'₁ N u hβ (hβt.trans htw) ht₂ (hx.trans htw) hxw v w
    _ = H * t ^ 5 * weakNorm v * weakNorm w := by dsimp only [H]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg ht _)) (weakNorm_nonneg _))
      (weakNorm_nonneg _)


/-- On a uniform strong ball the actual lower-edge mass derivative is
represented by its physical gradient with the order-six strong bound.
The two direction slots of its Hessian have the physical weak norm. -/
theorem newton_edge_gradient (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        (ℓ : ℝ) (hℓ : 0 < ℓ), 1 ≤ ℓ →
        let L := newtonEdgeOperators c F j hj hq ℓ hℓ
        ∀ (N : ℕ) {t β : ℝ} (u : ↥freeSpace),
          0 ≤ β → β ≤ t → t ≤ r → ‖u‖ ≤ t →
          ∃ P : TrialEinsteinCenterPullback L,
            (∀ v, trialWeakPhasePair (trialEinsteinCenterGradient P c N β u) v =
              fderiv ℝ (trialEinsteinCenterMass L c N β) u v) ∧
            ‖trialEinsteinCenterGradient P c N β u‖ ≤ C * t ^ 6 ∧
            ∀ v w, |fderiv ℝ (fderiv ℝ (trialEinsteinCenterMass L c N β)) u v w| ≤
              C * t ^ 5 * weakNorm v * weakNorm w := by
  obtain ⟨r, C, hr, hC, hBound⟩ := newton_edge_gradient_of_jets c
  refine ⟨r, C, hr, hC, ?_⟩
  intro F j hj q hq ℓ hℓ hℓ₁ L N t β u hβ hβt ht hu
  obtain ⟨y, hy, hyu⟩ := freeSpace_realize u.property
  have hEq : trialStrongPoint hy = u := Subtype.ext hyu
  subst u
  obtain ⟨J⟩ := newton_edge_window_jets c F j hj hq ℓ hℓ hy
  exact hBound F j hj hq ℓ hℓ hℓ₁ N hy J hβ hβt ht hu

end QG.Scalar.Laboratory
