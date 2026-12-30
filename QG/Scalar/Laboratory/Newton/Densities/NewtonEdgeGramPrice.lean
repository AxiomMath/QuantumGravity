import QG.Scalar.Laboratory.Newton.Densities.NewtonGramHessian
import QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

/-! Uniform weighted Gram estimates on the actual lower edges. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
  Geometry.Dirichlet
open private positionBump_abs_le_one positionBump_compactSupport edgeTaper_measurable
  edgePrimeTaper_measurable edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private local instance : NormedAddCommGroup (↥freeSpace →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (↥freeSpace →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

/-- A common bound on the actual lower edges for the sextic Gram and
its weak Hessian in two directions. -/
theorem newton_edge_gram_price :
    ∃ C : ℝ, 0 < C ∧
      ∀ (c : Constants) (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        (ℓ : ℝ) (hℓ : 0 < ℓ), 1 ≤ ℓ →
        let L := newtonEdgeOperators c F j hj hq ℓ hℓ
        ∀ {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)
          {t : ℝ} (x : ↥freeSpace), ‖x‖ ≤ t →
          |newtonCenterGram L hw hwC x| ≤ C * M * t ^ 6 ∧
          ∀ u v, |fderiv ℝ (fderiv ℝ (newtonCenterGram L hw hwC)) x u v| ≤
            C * M * t ^ 4 * weakNorm u * weakNorm v := by
  obtain ⟨C, hC, hPrice⟩ := newtonCenterGram_price
    (trialPositionBump_contDiff 2) positionBump_compactSupport positionBump_abs_le_one
  refine ⟨C, hC, ?_⟩
  intro c F j hj q hq ℓ hℓ hℓ₁ L w M hw hwC t x hxt
  exact hPrice L hℓ₁ (edgeTaper_measurable c F j)
    (fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k)) (edgeTaper_zero c F j hj hq)
    (edgePrimeTaper_measurable c j) (fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k))
    hw hwC x hxt

end QG.Scalar.Laboratory
