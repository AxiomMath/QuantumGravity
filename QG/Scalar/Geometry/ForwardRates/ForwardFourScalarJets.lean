import QG.Scalar.Geometry.MassVariation.MassRayStrongInputJets
import QG.Scalar.Geometry.MassVariation.MassRayStrongLoadProducts
import QG.Scalar.Geometry.MassVariation.MassRayDirichletEvaluation
import QG.Scalar.Geometry.MassVariation.MassRaySelectedEntrance
import QG.Scalar.Geometry.Dirichlet.WeakDerivatives
import QG.Scalar.Geometry.ForwardRates.SpectralLoadPairing

/-! Continuous linear representatives for the ordered input derivatives in
the exact strong product of homogeneous Dirichlet spaces. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Derivatives up to order three of a strong order-four scalar are bounded
continuous physical functions. -/
def fourScalarDerivativeBounded (a : List Axis) (ha : a.length ≤ 3) : ScalarCompletion 4 →L[ℝ] BoundedField :=
  scalarDerivativeBCF (a.take 1) (by simp) ∘L
    dirichletWord (a.drop 1) 2 (by simp; omega)

/-- Derivatives up to order four in spatial Lebesgue L⁶. -/
def fourScalarDerivativeSix (a : List Axis) (ha : a.length ≤ 4) : ScalarCompletion 4 →L[ℝ] SpatialLp 6 :=
  scalarDerivativeL6 (a.take 2) (by simp) ∘L
    dirichletWord (a.drop 2) 2 (by simp; omega)

/-- Positive-order derivatives up to order four in spatial Lebesgue L³. -/
def fourScalarDerivativeThree (a : List Axis) (h₀ : 0 < a.length) (ha : a.length ≤ 4) :
    ScalarCompletion 4 →L[ℝ] SpatialLp 3 :=
  scalarDerivativeL3 (a.take 2) (by simp; omega) (by simp) ∘L
    dirichletWord (a.drop 2) 2 (by simp; omega)

/-- Positive-order derivatives up to order five in spatial Lebesgue L². -/
def fourScalarDerivativeTwo (a : List Axis) (h₀ : 0 < a.length) (ha : a.length ≤ 5) :
    ScalarCompletion 4 →L[ℝ] SpatialLp 2 :=
  scalarDerivativeL2 (a.take 3) (by simp; omega) (by simp) ∘L
    dirichletWord (a.drop 3) 2 (by simp; omega)

theorem fourScalarDerivativeBounded_test (a : List Axis) (ha : a.length ≤ 3) (f : Test) :
    ⇑(fourScalarDerivativeBounded a ha (includeScalar 4 f)) = spatialDerivative f a := by
  rw [fourScalarDerivativeBounded, ContinuousLinearMap.comp_apply, dirichletWord_test,
    scalarDerivativeBCF_test]
  rw [← testDerivatives_apply, ← testDerivatives_append, List.take_append_drop, testDerivatives_apply]

theorem fourScalarDerivativeSix_test (a : List Axis) (ha : a.length ≤ 4) (f : Test) :
    ⇑(fourScalarDerivativeSix a ha (includeScalar 4 f)) =ᵐ[volume] spatialDerivative f a := by
  rw [fourScalarDerivativeSix, ContinuousLinearMap.comp_apply, dirichletWord_test,
    scalarDerivativeL6_test]
  rw [← testDerivatives_append, List.take_append_drop]
  exact ((testDerivatives a f).coeFn_toLp 6 volume).trans (.of_forall (congrFun (testDerivatives_apply a f)))

theorem fourScalarDerivativeThree_test (a : List Axis) (h₀ : 0 < a.length) (ha : a.length ≤ 4) (f : Test) :
    ⇑(fourScalarDerivativeThree a h₀ ha (includeScalar 4 f)) =ᵐ[volume] spatialDerivative f a := by
  rw [fourScalarDerivativeThree, ContinuousLinearMap.comp_apply, dirichletWord_test,
    scalarDerivativeL3_test]
  rw [← testDerivatives_append, List.take_append_drop]
  exact ((testDerivatives a f).coeFn_toLp 3 volume).trans (.of_forall (congrFun (testDerivatives_apply a f)))

theorem fourScalarDerivativeTwo_test (a : List Axis) (h₀ : 0 < a.length) (ha : a.length ≤ 5) (f : Test) :
    ⇑(fourScalarDerivativeTwo a h₀ ha (includeScalar 4 f)) =ᵐ[volume] spatialDerivative f a := by
  rw [fourScalarDerivativeTwo, ContinuousLinearMap.comp_apply, dirichletWord_test,
    scalarDerivativeL2_test]
  rw [← testDerivatives_append, List.take_append_drop]
  exact ((testDerivatives a f).coeFn_toLp 2 volume).trans (.of_forall (congrFun (testDerivatives_apply a f)))

open private dirichletWord_value from QG.Scalar.Geometry.MassVariation.MassRaySelectedEntrance
open private spatialDerivative_append from QG.Scalar.Geometry.ForwardRates.SpectralLoadPairing

/-- The bounded readout realizes the classical words through degree three
for every order-four input. -/
theorem fourScalarDerivativeBounded_value (a : List Axis) (ha : a.length ≤ 3) (u : ScalarCompletion 4) :
    ⇑(fourScalarDerivativeBounded a ha u) = spatialDerivative (dirichletValue 2 u) a := by
  let k := a.drop 1
  let h : k.length + 2 ≤ 4 := by simp [k]; omega
  have hDrop := dirichletWord_value k (m := 0) (n := 2) h u
  have hWord : spatialDerivative (dirichletValue 2 u) a =
      spatialDerivative (dirichletValue 0 (dirichletWord k 2 h u)) (a.take 1) := by
    calc
      _ = spatialDerivative (dirichletValue 2 u) (a.take 1 ++ k) :=
        (congrArg (spatialDerivative (dirichletValue 2 u)) (List.take_append_drop 1 a)).symm
      _ = _ := by rw [spatialDerivative_append, ← hDrop]
  rw [hWord]
  cases a with
  | nil => rfl
  | cons i a =>
    change ⇑(scalarDerivativeBCF [i] (by simp) (dirichletWord a 2 (by simpa only [k, List.drop_succ_cons, List.drop_zero] using h) u)) =
      partialD (dirichletValue 0 (dirichletWord a 2 (by simpa only [k, List.drop_succ_cons, List.drop_zero] using h) u)) i
    suffices he : ∀ v : ScalarCompletion 2, ⇑(scalarDerivativeBCF [i] (by simp) v) =
        partialD (dirichletValue 0 v) i by exact he _
    intro v
    have hForget : dirichletForget (le_refl 2) v = v := by
      refine (dense_scalar 2).induction_on v
        (isClosed_eq (dirichletForget (le_refl 2)).continuous continuous_id) ?_
      intro f
      simp only [dirichletForget_test]
    rw [dirichletValue, ContinuousLinearMap.comp_apply, hForget, scalarDerivativeBCF_partialD]

/-- Classical derivatives of a smooth represented order-four scalar
agree with the bounded linear L² readouts, including the fifth word. -/
theorem fourScalarDerivativeTwo_smooth (a : List Axis) (h₀ : 0 < a.length) (ha : a.length ≤ 5)
    (u : ScalarCompletion 4) (hu : ∀ m : ℕ, ContDiff ℝ m (⇑(dirichletValue 2 u) : Function3)) :
    ⇑(fourScalarDerivativeTwo a h₀ ha u) =ᵐ[volume] spatialDerivative (dirichletValue 2 u) a := by
  let k := a.drop 3
  let h : k.length + 2 ≤ 4 := by simp [k]; omega
  let v := dirichletWord k 2 h u
  have hDrop : ⇑(dirichletValue 0 v) = spatialDerivative (dirichletValue 2 u) k :=
    dirichletWord_value k (m := 0) (n := 2) h u
  have hValue : (fun x => scalarValue x v) = ⇑(dirichletValue 0 v) := by
    have hForget : dirichletForget (le_refl 2) v = v := by
      refine (dense_scalar 2).induction_on v
        (isClosed_eq (dirichletForget (le_refl 2)).continuous continuous_id) ?_
      intro f
      simp only [dirichletForget_test]
    funext x
    change scalarDerivativeBCF [] (by simp) v x =
      scalarDerivativeBCF [] (by simp) (dirichletForget (le_refl 2) v) x
    rw [hForget]
  have hSmooth (m : ℕ) : ContDiff ℝ m (fun x => scalarValue x v) := by
    rw [hValue, hDrop]
    exact spatial_smooth hu k m
  have hr := scalarDerivativeL2_of_smooth v hSmooth (a.take 3) (by simp; omega) (by simp)
  rw [hValue, hDrop, ← spatialDerivative_append, List.take_append_drop] at hr
  exact hr

private theorem fourSlots_agree {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (P : ScalarCompletion 4 →L[ℝ] SpatialLp p) (Q : ScalarCompletion 4 →L[ℝ] SpatialLp q)
    (h : ∀ f : Test, ⇑(P (includeScalar 4 f)) =ᵐ[volume] ⇑(Q (includeScalar 4 f))) (u : ScalarCompletion 4) :
    ⇑(P u) =ᵐ[volume] ⇑(Q u) := by
  obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (dense_scalar 4 u)
  choose f hf using hv
  have hf' : Tendsto (fun m => includeScalar 4 (f m)) atTop (𝓝 u) := by simpa only [hf] using hlim
  have hP := tendstoInMeasure_of_tendsto_Lp (P.continuous.continuousAt.tendsto.comp hf')
  have hQ := tendstoInMeasure_of_tendsto_Lp (Q.continuous.continuousAt.tendsto.comp hf')
  exact tendstoInMeasure_ae_unique hP (hQ.congr_left fun m => (h (f m)).symm)

/-- A smooth physical scalar realizes the completed L³ readouts. -/
theorem fourScalarDerivativeThree_smooth (a : List Axis) (h₀ : 0 < a.length) (ha : a.length ≤ 4)
    (u : ScalarCompletion 4) (hu : ∀ m : ℕ, ContDiff ℝ m (⇑(dirichletValue 2 u) : Function3)) :
    ⇑(fourScalarDerivativeThree a h₀ ha u) =ᵐ[volume] spatialDerivative (dirichletValue 2 u) a :=
  (fourSlots_agree (fourScalarDerivativeThree a h₀ ha) (fourScalarDerivativeTwo a h₀ (by omega))
    (fun f => (fourScalarDerivativeThree_test a h₀ ha f).trans
      (fourScalarDerivativeTwo_test a h₀ (by omega) f).symm) u).trans
    (fourScalarDerivativeTwo_smooth a h₀ (by omega) u hu)

/-- A smooth physical scalar realizes the positive-degree completed L⁶ readouts. -/
theorem fourScalarDerivativeSix_smooth (a : List Axis) (h₀ : 0 < a.length) (ha : a.length ≤ 4)
    (u : ScalarCompletion 4) (hu : ∀ m : ℕ, ContDiff ℝ m (⇑(dirichletValue 2 u) : Function3)) :
    ⇑(fourScalarDerivativeSix a ha u) =ᵐ[volume] spatialDerivative (dirichletValue 2 u) a :=
  (fourSlots_agree (fourScalarDerivativeSix a ha) (fourScalarDerivativeTwo a h₀ (by omega))
    (fun f => (fourScalarDerivativeSix_test a ha f).trans
      (fourScalarDerivativeTwo_test a h₀ (by omega) f).symm) u).trans
    (fourScalarDerivativeTwo_smooth a h₀ (by omega) u hu)

end QG.Scalar.Geometry.Dirichlet
