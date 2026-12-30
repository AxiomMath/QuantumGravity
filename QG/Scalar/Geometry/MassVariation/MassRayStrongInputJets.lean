import QG.Scalar.Geometry.MassVariation.MassRayStrongLoadProducts
import QG.Scalar.Geometry.MassVariation.MassRayDirichletEvaluation

/-! Continuous linear representatives for the ordered input derivatives in
the exact strong product of homogeneous Dirichlet spaces. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ContDiff
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- An ordered spatial differential between the two original scalar spaces. -/
def dirichletWord {s : ℕ} (a : List Axis) (t : ℕ) (h : a.length + t ≤ s) : ScalarCompletion s →L[ℝ] ScalarCompletion t :=
  match a with
  | [] => dirichletForget (by simpa using h)
  | i :: a => dirichletDeriv t i ∘L dirichletWord a (t + 1) (by
      simp only [List.length_cons] at h
      omega)

theorem dirichletWord_test {s : ℕ} (a : List Axis) (t : ℕ) (h : a.length + t ≤ s) (f : Test) :
    dirichletWord a t h (includeScalar s f) = includeScalar t (testDerivatives a f) := by
  induction a generalizing t with
  | nil => exact dirichletForget_test _ f
  | cons i a ih =>
    simp only [dirichletWord, ContinuousLinearMap.comp_apply, ih, dirichletDeriv_test,
      testDerivatives]

/-- Derivatives up to order five of a strong order-six scalar are bounded
continuous physical functions. -/
def strongScalarDerivativeBounded (a : List Axis) (ha : a.length ≤ 5) : ScalarCompletion 6 →L[ℝ] BoundedField :=
  scalarDerivativeBCF (a.take 1) (by simp) ∘L
    dirichletWord (a.drop 1) 2 (by simp; omega)

/-- Derivatives up to order six in spatial Lebesgue L⁶. -/
def strongScalarDerivativeSix (a : List Axis) (ha : a.length ≤ 6) : ScalarCompletion 6 →L[ℝ] SpatialLp 6 :=
  scalarDerivativeL6 (a.take 2) (by simp) ∘L
    dirichletWord (a.drop 2) 2 (by simp; omega)

/-- Positive-order derivatives up to order six in spatial Lebesgue L³. -/
def strongScalarDerivativeThree (a : List Axis) (h₀ : 0 < a.length) (ha : a.length ≤ 6) :
    ScalarCompletion 6 →L[ℝ] SpatialLp 3 :=
  scalarDerivativeL3 (a.take 2) (by simp; omega) (by simp) ∘L
    dirichletWord (a.drop 2) 2 (by simp; omega)

/-- Positive-order derivatives up to order seven in spatial Lebesgue L². -/
def strongScalarDerivativeTwo (a : List Axis) (h₀ : 0 < a.length) (ha : a.length ≤ 7) :
    ScalarCompletion 6 →L[ℝ] SpatialLp 2 :=
  scalarDerivativeL2 (a.take 3) (by simp; omega) (by simp) ∘L
    dirichletWord (a.drop 3) 2 (by simp; omega)

theorem strongScalarDerivativeBounded_test (a : List Axis) (ha : a.length ≤ 5) (f : Test) :
    ⇑(strongScalarDerivativeBounded a ha (includeScalar 6 f)) = spatialDerivative f a := by
  rw [strongScalarDerivativeBounded, ContinuousLinearMap.comp_apply, dirichletWord_test,
    scalarDerivativeBCF_test]
  rw [← testDerivatives_apply, ← testDerivatives_append, List.take_append_drop, testDerivatives_apply]

theorem strongScalarDerivativeSix_test (a : List Axis) (ha : a.length ≤ 6) (f : Test) :
    ⇑(strongScalarDerivativeSix a ha (includeScalar 6 f)) =ᵐ[volume] spatialDerivative f a := by
  rw [strongScalarDerivativeSix, ContinuousLinearMap.comp_apply, dirichletWord_test,
    scalarDerivativeL6_test]
  rw [← testDerivatives_append, List.take_append_drop]
  exact ((testDerivatives a f).coeFn_toLp 6 volume).trans (.of_forall (congrFun (testDerivatives_apply a f)))

theorem strongScalarDerivativeThree_test (a : List Axis) (h₀ : 0 < a.length) (ha : a.length ≤ 6) (f : Test) :
    ⇑(strongScalarDerivativeThree a h₀ ha (includeScalar 6 f)) =ᵐ[volume] spatialDerivative f a := by
  rw [strongScalarDerivativeThree, ContinuousLinearMap.comp_apply, dirichletWord_test,
    scalarDerivativeL3_test]
  rw [← testDerivatives_append, List.take_append_drop]
  exact ((testDerivatives a f).coeFn_toLp 3 volume).trans (.of_forall (congrFun (testDerivatives_apply a f)))

theorem strongScalarDerivativeTwo_test (a : List Axis) (h₀ : 0 < a.length) (ha : a.length ≤ 7) (f : Test) :
    ⇑(strongScalarDerivativeTwo a h₀ ha (includeScalar 6 f)) =ᵐ[volume] spatialDerivative f a := by
  rw [strongScalarDerivativeTwo, ContinuousLinearMap.comp_apply, dirichletWord_test,
    scalarDerivativeL2_test]
  rw [← testDerivatives_append, List.take_append_drop]
  exact ((testDerivatives a f).coeFn_toLp 2 volume).trans (.of_forall (congrFun (testDerivatives_apply a f)))

end QG.Scalar.Geometry.Dirichlet
