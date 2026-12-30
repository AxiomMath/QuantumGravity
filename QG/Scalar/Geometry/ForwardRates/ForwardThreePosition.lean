import QG.Scalar.Geometry.ForwardRates.ForwardThreeFourier
import QG.Scalar.Geometry.ForwardRates.ForwardThreeScalarJets
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixLower
/-! Bounded pointwise and interpolated physical entries of the free input
for the order-three stationary residual. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩


open private freeScalarInput freeScalarInput_approx from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixInputs
open private bounded_word_of_approx lp_word_of_approx from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixLower
open private position_smooth_orders from QG.Scalar.Geometry.ForwardRates.PositionInput

def phaseThreePositionInput (i : ScalarModel.Component) : Phase →L[ℝ] ScalarCompletion 3 :=
  freeScalarInput (s := 3) fun l h₀ hl => phaseThreePositionDerivativeLp l h₀ hl i

private theorem positionInputThree_approx {y : Amp} (hy : SmoothEnergy y) (i : ScalarModel.Component) :
    ∃ g : ℕ → Test, Tendsto (fun n => includeScalar 3 (g n)) atTop (𝓝 (phaseThreePositionInput i (coordinates 3 y))) ∧
      ∀ x, ∀ᶠ n in atTop, (⇑(g n)) =ᶠ[𝓝 x] position y i :=
  freeScalarInput_approx (s := 3) (fun l h₀ hl => phaseThreePositionDerivativeLp l h₀ hl i) (coordinates 3 y)
    (position_smooth_orders hy i) (Or.inr (position_memLp_six hy i))
    (fun l h₀ hl => phaseThreePositionDerivativeLp_ae l h₀ hl i hy)

/-- Position words through order two as bounded continuous fields. -/
def phaseThreePositionDerivativeBounded (a : List Axis) (ha : a.length ≤ 2)
    (i : ScalarModel.Component) : Phase →L[ℝ] BoundedField :=
  threeScalarDerivativeBounded a ha ∘L phaseThreePositionInput i

theorem phaseThreePositionDerivativeBounded_value (a : List Axis) (ha : a.length ≤ 2)
    (i : ScalarModel.Component) {y : Amp} (hy : SmoothEnergy y) :
    ⇑(phaseThreePositionDerivativeBounded a ha i (coordinates 3 y)) = spatialDerivative (position y i) a := by
  obtain ⟨g,hu,hf⟩ := positionInputThree_approx hy i
  exact bounded_word_of_approx a (threeScalarDerivativeBounded_test a ha) hu hf

/-- Position words through order three as Lebesgue L⁶ fields. -/
def phaseThreePositionDerivativeSix (a : List Axis) (ha : a.length ≤ 3)
    (i : ScalarModel.Component) : Phase →L[ℝ] SpatialLp 6 :=
  threeScalarDerivativeSix a ha ∘L phaseThreePositionInput i

theorem phaseThreePositionDerivativeSix_ae (a : List Axis) (ha : a.length ≤ 3)
    (i : ScalarModel.Component) {y : Amp} (hy : SmoothEnergy y) :
    ⇑(phaseThreePositionDerivativeSix a ha i (coordinates 3 y)) =ᵐ[volume] spatialDerivative (position y i) a := by
  obtain ⟨g,hu,hf⟩ := positionInputThree_approx hy i
  exact lp_word_of_approx a (threeScalarDerivativeSix_test a ha) hu hf

/-- Positive-order position words through order three as Lebesgue L³ fields. -/
def phaseThreePositionDerivativeThree (a : List Axis) (h₀ : 0 < a.length) (ha : a.length ≤ 3)
    (i : ScalarModel.Component) : Phase →L[ℝ] SpatialLp 3 :=
  threeScalarDerivativeThree a h₀ ha ∘L phaseThreePositionInput i

theorem phaseThreePositionDerivativeThree_ae (a : List Axis) (h₀ : 0 < a.length) (ha : a.length ≤ 3)
    (i : ScalarModel.Component) {y : Amp} (hy : SmoothEnergy y) :
    ⇑(phaseThreePositionDerivativeThree a h₀ ha i (coordinates 3 y)) =ᵐ[volume] spatialDerivative (position y i) a := by
  obtain ⟨g,hu,hf⟩ := positionInputThree_approx hy i
  exact lp_word_of_approx a (threeScalarDerivativeThree_test a h₀ ha) hu hf


end QG.Scalar.Geometry.Dirichlet
