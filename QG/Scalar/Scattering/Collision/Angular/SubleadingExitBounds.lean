import QG.Scalar.Scattering.Collision.Angular.SubleadingExit
import QG.Scalar.Scattering.Collision.Angular.SubleadingRepresentation
import QG.Scalar.Scattering.Collision.Angular.SubleadingTensorSquare

/-! L¹ prices for the actual scalar conversion, before and after the
higher-particle outputs and the middle evolution are included. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment

def subleadingL1 (u : Lp ℂ 2 phaseTwo) : ℝ := ∫ a, ‖u a‖ ∂phaseTwo

def subleadingTensorTarget (b a : Angle) : ℂ :=
  Complex.ofReal (2*Real.pi*subleadingTensorSquare (subleadingAngle b a))

namespace SmoothMixedCollision
variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)

/-- The norm and the two-column product in occupation zero only. -/
def SubleadingSlotBounds : Prop :=
  ∃ C ≥ (0 : ℝ), ∃ R : ℝ → ℝ, Tendsto R (𝓝[>] 0) (𝓝 0) ∧
    ∀ (ξ : ℝ) (hξ : 0 < ξ), let V := D.subleadingExit hξ
      0 ≤ R ξ ∧
      (∀ u, ‖V u 0‖ ≤ ξ*C*subleadingL1 u) ∧
      ∀ (u v : Lp ℂ 2 phaseTwo) (f g : Angle → ℂ), symmetricAngle f → symmetricAngle g →
        ⇑u =ᵐ[phaseTwo] f → ⇑v =ᵐ[phaseTwo] g →
        ‖⟪V v 0,V u 0⟫_ℂ - (ξ : ℂ)^2 * subleadingPairing subleadingTensorTarget f g‖ ≤
          ξ^2 * R ξ * subleadingL1 v * subleadingL1 u

/-- All three prices needed in the two-crossing identity for the full
unitary group. The middle displacement acts on the full exit column. -/
def SubleadingExitBounds : Prop :=
  ∃ C₀ : ℝ, ∃ C M R : ℝ → ℝ,
    Tendsto C (𝓝[>] 0) (𝓝 C₀) ∧ Tendsto M (𝓝[>] 0) (𝓝 0) ∧
    Tendsto R (𝓝[>] 0) (𝓝 0) ∧
    ∀ (ξ : ℝ) (hξ : 0 < ξ),
      let P := physicalRestCentre c ⟨ξ,hξ⟩
      let G := fixedTotalRestGroup P P.property (D.groups P)
      let V := D.subleadingExit hξ
      0 ≤ C ξ ∧ 0 ≤ M ξ ∧ 0 ≤ R ξ ∧
      (∀ u, ‖V u‖ ≤ ξ*C ξ*subleadingL1 u) ∧
      (∀ s : ℝ, |s| ≤ 1 → ∀ u, ‖G.U s (V u) - V u‖ ≤ ξ*M ξ*subleadingL1 u) ∧
      ∀ (u v : Lp ℂ 2 phaseTwo) (f g : Angle → ℂ), symmetricAngle f → symmetricAngle g →
        ⇑u =ᵐ[phaseTwo] f → ⇑v =ᵐ[phaseTwo] g →
        ‖⟪V v,V u⟫_ℂ - (ξ : ℂ)^2 * subleadingPairing subleadingTensorTarget f g‖ ≤
          ξ^2 * R ξ * subleadingL1 v * subleadingL1 u

end SmoothMixedCollision
end QG.Scalar.Scattering
