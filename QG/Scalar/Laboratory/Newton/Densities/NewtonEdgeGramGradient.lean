import QG.Scalar.Laboratory.Newton.Densities.NewtonGramPullback
import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeWindow

/-! The physical gradient of the weighted removal Gram on both lower edges. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open Geometry.Dirichlet
open private positionBump_abs_le_one positionBump_compactSupport edgeTaper_measurable
  edgePrimeTaper_measurable edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- The literal weighted lower-edge removal Gram has a physical derivative
whose strong norm is bounded by the weight cap times the fifth power of
the size of the strong phase, with a common constant for all edges. -/
theorem newton_edge_gram_gradient :
    ∃ C : ℝ, 0 < C ∧
      ∀ (c : Constants) (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        (ℓ : ℝ) (hℓ : 0 < ℓ), 1 ≤ ℓ →
        let L := newtonEdgeOperators c F j hj hq ℓ hℓ
        ∀ {w : Space3 → ℝ} {M : ℝ} (hw : Measurable w) (hwC : ∀ k, |w k| ≤ M)
          {t : ℝ} (x : ↥freeSpace), ‖x‖ ≤ t →
          ∃ g : ↥freeSpace, HasFDerivAt (newtonCenterGram L hw hwC) (trialWeakPhasePair g) x ∧
            ‖g‖ ≤ C * M * t ^ 5 := by
  obtain ⟨C, hC, hGrad⟩ := newton_center_gram_gradient (trialPositionBump_contDiff 4)
    positionBump_compactSupport positionBump_abs_le_one
  refine ⟨C, hC, ?_⟩
  intro c F j hj q hq ℓ hℓ hℓ₁ L w M hw hwC t x hx
  obtain ⟨y, hy, hyx⟩ := freeSpace_realize x.property
  have hEq : trialStrongPoint hy = x := Subtype.ext hyx
  subst x
  obtain ⟨J⟩ := newton_edge_window_jets c F j hj hq ℓ hℓ hy
  exact hGrad L hℓ₁ (edgeTaper_measurable c F j)
    (fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k)) (edgeTaper_zero c F j hj hq)
    (edgePrimeTaper_measurable c j) (fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k))
    hw hwC hy J hx

end QG.Scalar.Laboratory
