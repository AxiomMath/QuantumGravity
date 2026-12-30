import QG.Scalar.Laboratory.Newton.Densities.NewtonGramCoefficient
import QG.Scalar.Laboratory.Newton.Densities.NewtonIncrements
import QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

/-! The weighted removal Gram has degree six for every allowed weight.
It has no later Taylor increments. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open Geometry.Dirichlet
open private positionBump_abs_le_one positionBump_compactSupport edgeTaper_measurable
  edgePrimeTaper_measurable edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

set_option autoImplicit false
set_option synthInstance.maxSize 2048

theorem newton_gram_increments (c : Constants) (F : Profiles) (j : ℕ)
    (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q) (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓ₁ : 1 ≤ ℓ)
    {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M) :
    let K := newtonEdgeOperators c F j hj hq ℓ hℓ
    NewtonIncrements 6 (fun _ => newtonCenterGram K hw hwC) := by
  intro K
  obtain ⟨C,hC⟩ := newtonCenterGramCoefficient_bounds K hw hwC (trialPositionBump_contDiff 2)
    positionBump_compactSupport positionBump_abs_le_one hℓ₁ (edgeTaper_measurable c F j)
    (fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k)) (edgeTaper_zero c F j hj hq)
    (edgePrimeTaper_measurable c j) (fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k))
  let G := trialCenterIntegrateMultilinear (newtonCenterGramCoefficient K hw hwC)
    (fun u => (hC u).1) C (fun u => (hC u).2)
  refine newton_increments_constant G (funext fun x => ?_)
  exact integral_congr_ae (Eventually.of_forall fun b =>
    (newtonCenterGramCoefficient_diagonal K hw hwC x b).symm)

end QG.Scalar.Laboratory
