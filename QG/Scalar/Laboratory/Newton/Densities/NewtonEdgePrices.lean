import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeGradient
import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeGramGradient
import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeGramPrice
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelEstimate
import QG.Scalar.Laboratory.Newton.Flow.NewtonMassIncrements

/-! Simultaneous prices for the scalar, physical gradient and weak
Hessian in the two types of center integral. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open Geometry.Dirichlet
open private positionBump_abs_le_one positionBump_compactSupport edgeTaper_measurable
  edgePrimeTaper_measurable edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private weakNorm_nonneg from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

theorem newton_edge_mass_price (c : Constants) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
      ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        (ℓ : ℝ) (hℓ : 0 < ℓ), 1 ≤ ℓ →
        let L := newtonEdgeOperators c F j hj hq ℓ hℓ
        ∀ (N : ℕ) {t β : ℝ}, 0 ≤ β → β ≤ t → t ≤ r →
        ∀ x : ↥freeSpace, ‖x‖ ≤ t →
          NewtonKernelPrice x (trialEinsteinCenterMass L c N β) (K*t^7) (K*t^6) (K*t^5) := by
  obtain ⟨K,r,C,hK,hr,hC,mass⟩ := trialEinsteinInstalledCenterMass_bound c
    (trialPositionBump_contDiff 2) positionBump_compactSupport positionBump_abs_le_one
  obtain ⟨u,B,hu,_,grad⟩ := newton_edge_gradient c
  have hK' := zero_lt_one.trans_le hK
  refine ⟨min u (r/K),max C B,lt_min hu (div_pos hr hK'),hC.trans_le (le_max_left _ _),?_⟩
  intro F j hj q hq ℓ hℓ hℓ₁ L N t β hβ hβt ht x hx
  have ht₀ := hβ.trans hβt
  have hKt : K*t ≤ r := (mul_comm K t).trans_le
    ((le_div_iff₀ hK').mp (ht.trans (min_le_right _ _)))
  have hMass := mass L hℓ₁ (edgeTaper_measurable c F j)
    (fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k)) (edgeTaper_zero c F j hj hq)
    (edgePrimeTaper_measurable c j) (fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k))
    N x hβ hβt hKt hx
  obtain ⟨P,hP,hG,hH⟩ := grad F j hj hq ℓ hℓ hℓ₁ N x hβ hβt (ht.trans (min_le_left _ _)) hx
  have hd := (newton_mass_increments c F j hj hq ℓ hℓ hℓ₁ β).analyticAt N x
  have hD : HasFDerivAt (trialEinsteinCenterMass L c N β)
      (trialWeakPhasePair (trialEinsteinCenterGradient P c N β x)) x := by
    rw [ContinuousLinearMap.ext hP]
    exact hd.differentiableAt.hasFDerivAt
  refine ⟨hMass.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    ⟨_,hD,hG.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩,?_⟩
  intro v w
  exact (hH v w).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (weakNorm_nonneg _))
      (weakNorm_nonneg _))

theorem newton_edge_weighted_price :
    ∃ K > (0:ℝ), ∀ (c : Constants) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
      {q : ℝ} (hq : 1 ≤ q) (ℓ : ℝ) (hℓ : 0 < ℓ), 1 ≤ ℓ →
      let L := newtonEdgeOperators c F j hj hq ℓ hℓ
      ∀ {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ p, |w p| ≤ M),
      ∀ {t : ℝ} (x : ↥freeSpace), ‖x‖ ≤ t →
        NewtonKernelPrice x (newtonCenterGram L hw hwC) (K*M*t^6) (K*M*t^5) (K*M*t^4) := by
  obtain ⟨A,hA,gram⟩ := newton_edge_gram_price
  obtain ⟨B,_,grad⟩ := newton_edge_gram_gradient
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  intro c F j hj q hq ℓ hℓ hℓ₁ L w M hw hwC t x hx
  have ht := (norm_nonneg _).trans hx
  have hM := (abs_nonneg _).trans (hwC 0)
  have ha := mul_le_mul_of_nonneg_right (le_max_left A B) hM
  have hb := mul_le_mul_of_nonneg_right (le_max_right A B) hM
  obtain ⟨h,hH⟩ := gram c F j hj hq ℓ hℓ hℓ₁ hw hwC x hx
  obtain ⟨g,hg,hG⟩ := grad c F j hj hq ℓ hℓ hℓ₁ hw hwC x hx
  refine ⟨h.trans (mul_le_mul_of_nonneg_right ha (by positivity)),
    ⟨g,hg,hG.trans (mul_le_mul_of_nonneg_right hb (by positivity))⟩,?_⟩
  intro v u
  exact (hH v u).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (by positivity)) (weakNorm_nonneg _)) (weakNorm_nonneg _))

end QG.Scalar.Laboratory
