import QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit
import QG.Scalar.Geometry.MassVariation.MassRayHessianTranslation
import QG.Geometry.Hamiltonian.MomentumL2
import QG.Geometry.Constraints.Translations

/-! The native order-zero Dirichlet gradient and its translation jets on
the dense Schwartz tests. -/

noncomputable section
open Filter Set MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

open private scalarOrderZeroShift scalarOrderZeroShift_test from
  QG.Scalar.Geometry.MassVariation.MassRayHessianTranslation
open private scalarGradient_apply_slot from QG.Scalar.Geometry.Dirichlet.StrongSlot
open private hasFDerivAt_shiftTest shiftDifferential_apply lineDeriv_shift lineDeriv_comm
  testDerivatives_shift from QG.Geometry.Constraints.Translations
open private spatialDifferentialWord_clm from QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit

private def firstOrderIndex (s : ℕ) : Orders s := ⟨⟨0, Nat.zero_lt_succ _⟩, Fin.elim0⟩

/-- Read the tensor of first spatial gradients in the scalar order-zero completion. -/
def scalarZeroGradient : ScalarCompletion 0 →L[ℝ] TensorL2 :=
  PiLp.proj 2 (fun _ : Orders 0 => TensorL2) (𝕜 := ℝ) (firstOrderIndex 0) ∘L
    (scalarSpace 0).subtypeL

theorem scalarZeroGradient_bound (u : ScalarCompletion 0) : ‖scalarZeroGradient u‖ ≤ ‖u‖ :=
  PiLp.norm_apply_le u.val (firstOrderIndex 0)

theorem scalarZeroGradient_injective : Function.Injective scalarZeroGradient := by
  intro u v h
  apply Subtype.ext
  apply PiLp.ext
  intro a
  have he : a = firstOrderIndex 0 := by
    rcases a with ⟨⟨n, hn⟩, d⟩
    have hz : n = 0 := by omega
    subst n
    have hd : d = Fin.elim0 := funext fun x => x.elim0
    subst d
    rfl
  exact he.symm ▸ h

private theorem scalarZeroGradient_test (f : Test) :
    scalarZeroGradient (includeScalar 0 f) = scalarGradient f := rfl

private theorem scalarOrderZeroShift_zero (u : ScalarCompletion 0) : scalarOrderZeroShift 0 u = u := by
  refine (dense_scalar 0).induction_on u
    (isClosed_eq (scalarOrderZeroShift 0).continuous continuous_id) ?_
  intro f
  rw [scalarOrderZeroShift_test]
  congr 1
  ext x
  simp only [shiftTest_apply, add_zero]

private theorem scalarL2_shift_smooth (f : Test) (n : ℕ) :
    ContDiff ℝ n (fun x : Space3 => scalarL2 (shiftTest x f)) := by
  simpa only [Function.comp_def, sobL2_test] using (sobL2 0).contDiff.comp (smooth_shiftTest 1 1 f n)

private theorem scalarL2_shift_direction (f : Test) (i : Axis) :
    spatialDirection i (fun x : Space3 => scalarL2 (shiftTest x f)) =
      fun x => scalarL2 (shiftTest x (testD i f)) := by
  funext x
  have hd := (sobL2 0).hasFDerivAt.comp x (hasFDerivAt_shiftTest 1 1 f x)
  have hd' := DFunLike.congr_fun hd.fderiv (axis i)
  have he : fderiv ℝ (fun x : Space3 => scalarL2 (shiftTest x f)) x (axis i) =
      scalarL2 (shiftTest x (testD i f)) := by
    rw [show ((sobL2 0) ∘ fun y => includeTest 1 1 (shiftTest y f)) =
      (fun y => scalarL2 (shiftTest y f)) from funext fun y => sobL2_test 0 _] at hd'
    have hD : LineDeriv.lineDerivOp (axis i) f = testD i f := by
      ext y
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
      rfl
    simpa only [ContinuousLinearMap.comp_apply, shiftDifferential_apply,
      lineDeriv_shift, hD, sobL2_test] using hd'
  exact he

private theorem scalarGradient_shift_smooth (f : Test) (n : ℕ) :
    ContDiff ℝ n (fun x : Space3 => scalarGradient (shiftTest x f)) := by
  apply (contDiff_piLp 2).mpr
  rintro ⟨i,j⟩
  simp only [scalarGradient_apply_slot]
  by_cases h : j = 0
  · simp only [ite_eq_left h]
    have he (x : Space3) : testD i (shiftTest x f) = shiftTest x (testD i f) :=
      lineDeriv_shift (axis i) x f
    simp only [he]
    exact scalarL2_shift_smooth _ _
  · simp only [ite_eq_right h]
    exact contDiff_const

private theorem scalarGradient_shift_direction (f : Test) (i : Axis) :
    spatialDirection i (fun x : Space3 => scalarGradient (shiftTest x f)) =
      fun x => scalarGradient (shiftTest x (testD i f)) := by
  funext x
  apply PiLp.ext
  rintro ⟨j,k⟩
  let P := PiLp.proj 2 (fun _ : Axis × Axis => RealL2) (𝕜 := ℝ) (j,k)
  have h := congrFun (spatialDifferentialWord_clm P (scalarGradient_shift_smooth f) [i]) x
  change P (spatialDirection i (fun x : Space3 => scalarGradient (shiftTest x f)) x) = _
  change spatialDirection i (P ∘ fun x : Space3 => scalarGradient (shiftTest x f)) x =
    P (spatialDirection i (fun x : Space3 => scalarGradient (shiftTest x f)) x) at h
  rw [← h]
  have he (u : Test) : P ∘ (fun x : Space3 => scalarGradient (shiftTest x u)) =
      if k = 0 then (fun x : Space3 => scalarL2 (shiftTest x (testD j u))) else 0 := by
    funext y
    change scalarGradient (shiftTest y u) (j,k) = _
    simp only [scalarGradient_apply_slot, show testD j (shiftTest y u) = shiftTest y (testD j u) from
      lineDeriv_shift (axis j) y u]
    split <;> rfl
  change spatialDirection i (P ∘ fun x : Space3 => scalarGradient (shiftTest x f)) x =
    (P ∘ fun x : Space3 => scalarGradient (shiftTest x (testD i f))) x
  rw [he,he]
  by_cases hk : k = 0
  · simp only [ite_eq_left hk, scalarL2_shift_direction]
    have he' (u : Test) : testD i (testD j u) = testD j (testD i u) := by
      exact lineDeriv_comm (axis i) (axis j) u
    rw [he']
  · simp only [ite_eq_right hk, spatialDirection]
    rw [show (0 : Space3 → RealL2) = fun _ => 0 from rfl, fderiv_const_apply, zero_apply]

/-- The translated weak gradient of a Schwartz test is smooth to every order. -/
theorem scalarZeroGradient_test_shift_contDiff (f : Test) (n : ℕ) :
    ContDiff ℝ n (fun x => scalarZeroGradient (scalarOrderZeroShift x (includeScalar 0 f))) := by
  simp only [scalarOrderZeroShift_test, scalarZeroGradient_test]
  exact scalarGradient_shift_smooth f n

/-- Derivatives of the translated weak gradient are the actual ordered
test derivatives in spatial L² coordinates. -/
theorem scalarZeroGradient_test_shift_word (f : Test) (l : List Axis) :
    spatialDifferentialWord (fun x => scalarZeroGradient (scalarOrderZeroShift x (includeScalar 0 f))) l =
      fun x => scalarGradient (testDerivatives l (shiftTest x f)) := by
  simp only [scalarOrderZeroShift_test, scalarZeroGradient_test, testDerivatives_shift]
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [spatialDifferentialWord_cons, ih, scalarGradient_shift_direction]
    rfl

end QG.Scalar.Geometry.Dirichlet
