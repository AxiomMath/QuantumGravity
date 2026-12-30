import QG.Scalar.Geometry.ForwardRates.ForwardFourFourier
import QG.Scalar.Geometry.ForwardRates.ForwardFourScalarJets
import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixLower
/-! Bounded pointwise and interpolated physical entries of the free input
for the order-four stationary residual. -/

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

def phaseFourPositionInput (i : ScalarModel.Component) : Phase →L[ℝ] ScalarCompletion 4 :=
  freeScalarInput (s := 4) fun l h₀ hl => phaseFourPositionDerivativeLp l h₀ hl i

private theorem positionInputFour_approx {y : Amp} (hy : SmoothEnergy y) (i : ScalarModel.Component) :
    ∃ g : ℕ → Test, Tendsto (fun n => includeScalar 4 (g n)) atTop (𝓝 (phaseFourPositionInput i (coordinates 4 y))) ∧
      ∀ x, ∀ᶠ n in atTop, (⇑(g n)) =ᶠ[𝓝 x] position y i :=
  freeScalarInput_approx (s := 4) (fun l h₀ hl => phaseFourPositionDerivativeLp l h₀ hl i) (coordinates 4 y)
    (position_smooth_orders hy i) (Or.inr (position_memLp_six hy i))
    (fun l h₀ hl => phaseFourPositionDerivativeLp_ae l h₀ hl i hy)

/-- Position words through order three as bounded continuous fields. -/
def phaseFourPositionDerivativeBounded (a : List Axis) (ha : a.length ≤ 3)
    (i : ScalarModel.Component) : Phase →L[ℝ] BoundedField :=
  fourScalarDerivativeBounded a ha ∘L phaseFourPositionInput i

theorem phaseFourPositionDerivativeBounded_value (a : List Axis) (ha : a.length ≤ 3)
    (i : ScalarModel.Component) {y : Amp} (hy : SmoothEnergy y) :
    ⇑(phaseFourPositionDerivativeBounded a ha i (coordinates 4 y)) = spatialDerivative (position y i) a := by
  obtain ⟨g,hu,hf⟩ := positionInputFour_approx hy i
  exact bounded_word_of_approx a (fourScalarDerivativeBounded_test a ha) hu hf

/-- Position words through order four as Lebesgue L⁶ fields. -/
def phaseFourPositionDerivativeSix (a : List Axis) (ha : a.length ≤ 4)
    (i : ScalarModel.Component) : Phase →L[ℝ] SpatialLp 6 :=
  fourScalarDerivativeSix a ha ∘L phaseFourPositionInput i

theorem phaseFourPositionDerivativeSix_ae (a : List Axis) (ha : a.length ≤ 4)
    (i : ScalarModel.Component) {y : Amp} (hy : SmoothEnergy y) :
    ⇑(phaseFourPositionDerivativeSix a ha i (coordinates 4 y)) =ᵐ[volume] spatialDerivative (position y i) a := by
  obtain ⟨g,hu,hf⟩ := positionInputFour_approx hy i
  exact lp_word_of_approx a (fourScalarDerivativeSix_test a ha) hu hf

/-- Positive-order position words through order four as Lebesgue L³ fields. -/
def phaseFourPositionDerivativeThree (a : List Axis) (h₀ : 0 < a.length) (ha : a.length ≤ 4)
    (i : ScalarModel.Component) : Phase →L[ℝ] SpatialLp 3 :=
  fourScalarDerivativeThree a h₀ ha ∘L phaseFourPositionInput i

theorem phaseFourPositionDerivativeThree_ae (a : List Axis) (h₀ : 0 < a.length) (ha : a.length ≤ 4)
    (i : ScalarModel.Component) {y : Amp} (hy : SmoothEnergy y) :
    ⇑(phaseFourPositionDerivativeThree a h₀ ha i (coordinates 4 y)) =ᵐ[volume] spatialDerivative (position y i) a := by
  obtain ⟨g,hu,hf⟩ := positionInputFour_approx hy i
  exact lp_word_of_approx a (fourScalarDerivativeThree_test a h₀ ha) hu hf


end QG.Scalar.Geometry.Dirichlet
