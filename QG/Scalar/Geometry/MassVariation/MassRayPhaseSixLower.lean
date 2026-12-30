import QG.Scalar.Geometry.MassVariation.MassRayPhaseSixInputs

/-! Bounded pointwise and interpolated physical entries of the free input
for the order-six stationary residual. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

open private positionInputSix_approx velocityInputSix_approx from QG.Scalar.Geometry.MassVariation.MassRayPhaseSixInputs

private theorem bounded_word_of_approx {s : ℕ} {u : ScalarCompletion s} (a : List Axis)
    {L : ScalarCompletion s →L[ℝ] BoundedField}
    (hL : ∀ f : Test, ⇑(L (includeScalar s f)) = spatialDerivative f a)
    {g : ℕ → Test} {f : Function3}
    (hu : Tendsto (fun n => includeScalar s (g n)) atTop (𝓝 u))
    (hf : ∀ x, ∀ᶠ n in atTop, (⇑(g n)) =ᶠ[𝓝 x] f) :
    ⇑(L u) = spatialDerivative f a := by
  funext x
  have hc : Continuous (fun z : ScalarCompletion s => L z x) :=
    (BoundedContinuousFunction.lipschitz_eval_const x).continuous.comp L.continuous
  apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp hu)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hf x] with n hn
  exact (spatial_congr_nhds hn a).eq_of_nhds.symm.trans ((congrFun (hL (g n)) x).symm)

private theorem lp_word_of_approx {s : ℕ} {u : ScalarCompletion s} (a : List Axis)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {L : ScalarCompletion s →L[ℝ] SpatialLp p}
    (hL : ∀ f : Test, ⇑(L (includeScalar s f)) =ᵐ[volume] spatialDerivative f a)
    {g : ℕ → Test} {f : Function3}
    (hu : Tendsto (fun n => includeScalar s (g n)) atTop (𝓝 u))
    (hf : ∀ x, ∀ᶠ n in atTop, (⇑(g n)) =ᶠ[𝓝 x] f) :
    ⇑(L u) =ᵐ[volume] spatialDerivative f a := by
  have hcon := L.continuous.continuousAt.tendsto.comp hu
  obtain ⟨n,hn,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hcon).exists_seq_tendsto_ae
  filter_upwards [hlim,ae_all_iff.mpr fun j => hL (g j)] with x hx htests
  apply tendsto_nhds_unique hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hn.tendsto_atTop.eventually (hf x)] with j hj
  exact (spatial_congr_nhds hj a).eq_of_nhds.symm.trans (htests (n j)).symm

/-- Position words through order five as bounded continuous fields. -/
def phaseSixPositionDerivativeBounded (a : List Axis) (ha : a.length ≤ 5)
    (i : ScalarModel.Component) : Phase →L[ℝ] BoundedField :=
  strongScalarDerivativeBounded a ha ∘L phaseSixPositionInput i

theorem phaseSixPositionDerivativeBounded_value (a : List Axis) (ha : a.length ≤ 5)
    (i : ScalarModel.Component) {y : Amp} (hy : SmoothEnergy y) :
    ⇑(phaseSixPositionDerivativeBounded a ha i (coordinates 6 y)) = spatialDerivative (position y i) a := by
  obtain ⟨g,hu,hf⟩ := positionInputSix_approx hy i
  exact bounded_word_of_approx a (strongScalarDerivativeBounded_test a ha) hu hf

/-- Position words through order six as Lebesgue L⁶ fields. -/
def phaseSixPositionDerivativeSix (a : List Axis) (ha : a.length ≤ 6)
    (i : ScalarModel.Component) : Phase →L[ℝ] SpatialLp 6 :=
  strongScalarDerivativeSix a ha ∘L phaseSixPositionInput i

theorem phaseSixPositionDerivativeSix_ae (a : List Axis) (ha : a.length ≤ 6)
    (i : ScalarModel.Component) {y : Amp} (hy : SmoothEnergy y) :
    ⇑(phaseSixPositionDerivativeSix a ha i (coordinates 6 y)) =ᵐ[volume] spatialDerivative (position y i) a := by
  obtain ⟨g,hu,hf⟩ := positionInputSix_approx hy i
  exact lp_word_of_approx a (strongScalarDerivativeSix_test a ha) hu hf

/-- Positive-order position words through order six as Lebesgue L³ fields. -/
def phaseSixPositionDerivativeThree (a : List Axis) (h₀ : 0 < a.length) (ha : a.length ≤ 6)
    (i : ScalarModel.Component) : Phase →L[ℝ] SpatialLp 3 :=
  strongScalarDerivativeThree a h₀ ha ∘L phaseSixPositionInput i

theorem phaseSixPositionDerivativeThree_ae (a : List Axis) (h₀ : 0 < a.length) (ha : a.length ≤ 6)
    (i : ScalarModel.Component) {y : Amp} (hy : SmoothEnergy y) :
    ⇑(phaseSixPositionDerivativeThree a h₀ ha i (coordinates 6 y)) =ᵐ[volume] spatialDerivative (position y i) a := by
  obtain ⟨g,hu,hf⟩ := positionInputSix_approx hy i
  exact lp_word_of_approx a (strongScalarDerivativeThree_test a h₀ ha) hu hf

private def scalarFiveDerivativeBounded (a : List Axis) (ha : a.length ≤ 4) :
    ScalarCompletion 5 →L[ℝ] BoundedField :=
  scalarDerivativeBCF (a.take 1) (by simp) ∘L dirichletWord (a.drop 1) 2 (by simp; omega)

private theorem scalarFiveDerivativeBounded_test (a : List Axis) (ha : a.length ≤ 4) (f : Test) :
    ⇑(scalarFiveDerivativeBounded a ha (includeScalar 5 f)) = spatialDerivative f a := by
  rw [scalarFiveDerivativeBounded, ContinuousLinearMap.comp_apply, dirichletWord_test,
    scalarDerivativeBCF_test, ← testDerivatives_apply, ← testDerivatives_append,
    List.take_append_drop, testDerivatives_apply]

/-- Velocity words through order four as bounded continuous fields. -/
def phaseSixVelocityDerivativeBounded (a : List Axis) (ha : a.length ≤ 4)
    (i : ScalarModel.Component) : Phase →L[ℝ] BoundedField :=
  scalarFiveDerivativeBounded a ha ∘L phaseSixVelocityInput i

theorem phaseSixVelocityDerivativeBounded_value (a : List Axis) (ha : a.length ≤ 4)
    (i : ScalarModel.Component) {y : Amp} (hy : SmoothEnergy y) :
    ⇑(phaseSixVelocityDerivativeBounded a ha i (coordinates 6 y)) = spatialDerivative (velocity y i) a := by
  obtain ⟨g,hu,hf⟩ := velocityInputSix_approx hy i
  exact bounded_word_of_approx a (scalarFiveDerivativeBounded_test a ha) hu hf

end QG.Scalar.Geometry.Dirichlet
