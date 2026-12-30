import QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledGradientPullback

/-! Pullbacks and uniform center adjoint bounds for the installed lower-edge operators. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open Geometry.Dirichlet
open private positionBump_abs_le_one positionBump_compactSupport edgeTaper_measurable
  edgePrimeTaper_measurable edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private trialWeakPhasePair_left_injective
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledGradientPullback

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- All lower-edge pullbacks share the same localization adjoint, with a
uniform strong operator bound and strong continuity in the center. -/
theorem newton_edge_pullback_bounds :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ (c : Constants) (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q)
        (ℓ : ℝ) (hℓ : 0 < ℓ), 1 ≤ ℓ →
        let L := newtonEdgeOperators c F j hj hq ℓ hℓ
        Nonempty (TrialEinsteinCenterPullback L) ∧ (∀ b, ‖L.localize b‖ ≤ K) ∧
          ∀ P : TrialEinsteinCenterPullback L,
            (∀ b, ‖P.localizeAdjoint b‖ ≤ K) ∧
              ∀ x : ↥freeSpace, Continuous (fun b => P.localizeAdjoint b x) := by
  obtain ⟨K, hK, hInstalled⟩ := trialEinsteinInstalledGradientPullback
    (trialPositionBump_contDiff 2) positionBump_compactSupport positionBump_abs_le_one
  refine ⟨K, hK, ?_⟩
  intro c F j hj q hq ℓ hℓ hℓ₁ L
  obtain ⟨P₀, hOp, _, hCont⟩ := hInstalled L hℓ₁
    (edgeTaper_measurable c F j) (fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k))
    (edgeTaper_zero c F j hj hq)
    (edgePrimeTaper_measurable c j) (fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k))
  refine ⟨⟨P₀⟩, fun b => (hOp b).1, ?_⟩
  intro P
  have hEq : P.localizeAdjoint = P₀.localizeAdjoint := by
    funext b
    apply ContinuousLinearMap.ext
    intro x
    apply trialWeakPhasePair_left_injective
    intro v
    rw [P.localize_identity, P₀.localize_identity]
  rw [hEq]
  exact ⟨fun b => (hOp b).2, hCont⟩

/-- The actual lower-edge center operators have a physical pullback
for every allowed taper and every window scale at least one. -/
theorem newton_edge_pullback (c : Constants) (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
    {q : ℝ} (hq : 1 ≤ q) (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓ₁ : 1 ≤ ℓ) :
    Nonempty (TrialEinsteinCenterPullback (newtonEdgeOperators c F j hj hq ℓ hℓ)) := by
  obtain ⟨_, _, hBounds⟩ := newton_edge_pullback_bounds
  exact (hBounds c F j hj hq ℓ hℓ hℓ₁).1

end QG.Scalar.Laboratory
