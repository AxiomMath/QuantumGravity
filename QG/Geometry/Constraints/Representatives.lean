import QG.Geometry.Constraints.SobOperators
import QG.Geometry.Constraints.SobProduct
import QG.Geometry.Constraints.Translations
import QG.Geometry.Constraints.VanishingFlux

/-! Continuous representatives of the weighted completions. The target
of the weighted evaluation map uses the full exponent 3/4 + d. Closedness
of the gradient graph identifies continuous derivatives up to the last
order below the L⁴ cutoff. -/

noncomputable section
open Filter
open scoped Topology BoundedContinuousFunction
namespace QG.Geometry
open ScalarModel

private def weightedTestValue (d : ℕ) : Test →L[ℝ] BoundedField :=
  SchwartzMap.toBoundedContinuousFunctionCLM ℝ Space3 ℝ ∘L weightTest ((3+4*(d : ℝ))/4)

private theorem recover_test (d : ℕ) (f : Test) (x : Space3) :
    weight (3+4*d) x * weightedTestValue d f x = f x := by
  change weight (3+4*d) x * weightTest ((3+4*(d : ℝ))/4) f x = _
  rw [weightTest_apply, weight, ← mul_assoc, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
  push_cast
  rw [show -((3+4*(d : ℝ))/4)/2 + 1/2 * ((3+4*(d : ℝ))/4) = 0 by ring,
    Real.rpow_zero, one_mul]

theorem weight_pos (d : ℕ) (x : Space3) : 0 < weight d x := by
  unfold weight
  positivity

private theorem weightedTestValue_bound (s d : ℕ) :
    ∃ C : ℝ, ∀ f : Test, ‖weightedTestValue d f‖ ≤ C * ‖includeTest (s+1) d f‖ := by
  obtain ⟨C, hC, h⟩ := component_evaluation d
  refine ⟨C, fun f => BoundedContinuousFunction.norm_le_of_nonempty.mpr fun x => ?_⟩
  apply le_of_mul_le_mul_left _ (weight_pos (3+4*d) x)
  rw [← Real.norm_of_nonneg (weight_pos (3+4*d) x).le, ← norm_mul, recover_test,
    Real.norm_of_nonneg (weight_pos _ _).le]
  exact (h f x).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (includeTest_norm_mono (by omega) le_rfl _) hC.le)
      (weight_pos _ _).le)

def sobWeightedValue (s d : ℕ) : Sob (s+1) d →L[ℝ] BoundedField :=
  (weightedTestValue d).toLinearMap.extendOfNorm (includeTest (s+1) d).toLinearMap

def sobValue (s d : ℕ) : Sob (s+1) d →L[ℝ] BoundedField :=
  ContinuousLinearMap.mul ℝ BoundedField (weightBCF (3+4*d)) ∘L sobWeightedValue s d

def sobEval (s d : ℕ) (x : Space3) : Sob (s+1) d →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ x) ∘L sobValue s d

theorem sobValue_weight (s d : ℕ) (u : Sob (s+1) d) (x : Space3) :
    sobValue s d u x = weight (3+4*d) x * sobWeightedValue s d u x := rfl

theorem sobValue_test (s d : ℕ) (f : Test) :
    ⇑(sobValue s d (includeTest (s+1) d f)) = ⇑f := by
  have he : sobWeightedValue s d (includeTest (s+1) d f) = weightedTestValue d f :=
    LinearMap.extendOfNorm_eq (dense_tests _ _) (weightedTestValue_bound s d) f
  funext x
  rw [sobValue_weight, he, recover_test]

theorem sobValue_falls (s d : ℕ) (u : Sob (s+1) d) :
    Falls (3+4*d) (sobValue s d u) :=
  ⟨fun _ => sobWeightedValue s d u, analyticAt_const, .of_forall fun _ => sobValue_weight s d u⟩

theorem sobValue_bound (s d : ℕ) (u : Sob (s+1) d) (x : Space3) :
    ‖sobValue s d u x‖ ≤ weight (3+4*d) x * (‖sobWeightedValue s d‖ * ‖u‖) := by
  rw [sobValue_weight, norm_mul, Real.norm_of_nonneg (weight_pos _ _).le]
  exact mul_le_mul_of_nonneg_left (((sobWeightedValue s d u).norm_coe_le_norm x).trans
    ((sobWeightedValue s d).le_opNorm u)) (weight_pos _ _).le

theorem sobValue_decay {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s d : ℕ}
    {u : X → Sob (s+1) d} (ha : AnalyticAt ℝ u 0) :
    Decay (3+4*d) (fun z => ⇑(sobValue s d (u z))) :=
  ⟨_, ((sobWeightedValue s d).analyticAt _).comp ha, .of_forall fun z => sobValue_weight s d (u z)⟩

theorem sobValue_forget {s d t e : ℕ} (hs : t ≤ s) (hd : e ≤ d) (u : Sob (s+1) d) :
    ⇑(sobValue t e (forgetOrder (s+1) d (t+1) e u)) = ⇑(sobValue s d u) := by
  suffices sobValue t e (forgetOrder (s+1) d (t+1) e u) = sobValue s d u by rw [this]
  refine (dense_tests _ _).induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  ext x
  rw [forgetOrder_test (Nat.succ_le_succ hs) hd, sobValue_test, sobValue_test]

theorem sobValue_mul (s d e : ℕ) (u : Sob (s+1) d) (v : Sob (s+1) e) :
    ⇑(sobValue s (d+e) (sobMul s d e u v)) = fun x => sobValue s d u x * sobValue s e v x := by
  suffices sobValue s (d+e) (sobMul s d e u v) = sobValue s d u * sobValue s e v by rw [this]; rfl
  refine (dense_tests _ _).induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  refine (dense_tests _ _).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro g
  ext x
  rw [sobMul_test, BoundedContinuousFunction.mul_apply, sobValue_test,
    sobValue_test, sobValue_test, multiplyTest_apply]

theorem sobValue_shift (s d : ℕ) (u : Sob (s+1) d) (x y : Space3) :
    sobValue s d (sobShift (s+1) d x u) y = sobValue s d u (y+x) := by
  change sobEval s d y (sobShift (s+1) d x u) = sobEval s d (y+x) u
  refine (dense_tests _ _).induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  change sobValue s d (sobShift (s+1) d x (includeTest (s+1) d f)) y =
    sobValue s d (includeTest (s+1) d f) (y+x)
  rw [sobShift_test, sobValue_test, sobValue_test, shiftTest_apply]

private def gradientComponent (i : Axis) : BoundedField →L[ℝ] BoundedGradient :=
  (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ)
    ).compLeftContinuousBounded Space3

private def sobGradient (s d : ℕ) : Sob (s+2) d →L[ℝ] BoundedGradient :=
  ∑ i, gradientComponent i ∘L sobValue s (d+1) ∘L sobDeriv (s+1) d i

private theorem sobGradient_apply (s d : ℕ) (u : Sob (s+2) d) (x : Space3) :
    sobGradient s d u x = ∑ i, sobValue s (d+1) (sobDeriv (s+1) d i u) x •
      (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ) := by
  rw [sobGradient, sum_apply, BoundedContinuousFunction.sum_apply]
  rfl

private theorem hasFDerivAt_sobValue (s d : ℕ) (u : Sob (s+2) d) (x : Space3) :
    HasFDerivAt (⇑(sobValue (s+1) d u)) (sobGradient s d u x) x := by
  suffices (sobValue (s+1) d u, sobGradient s d u) ∈ gradientGraph from this x
  refine (dense_tests _ _).induction_on u
    (gradientGraph_closed.preimage ((sobValue (s+1) d).prod (sobGradient s d)).continuous) ?_
  intro f y
  change HasFDerivAt (⇑(sobValue (s+1) d (includeTest (s+2) d f)))
    (sobGradient s d (includeTest (s+2) d f) y) y
  simp only [sobGradient_apply, sobDeriv_test, sobValue_test, testD_apply, ← fderiv_partialD]
  exact f.hasFDerivAt y

theorem sobValue_deriv (s d : ℕ) (i : Axis) (u : Sob (s+2) d) :
    partialD (sobValue (s+1) d u) i = ⇑(sobValue s (d+1) (sobDeriv (s+1) d i u)) := by
  funext x
  rw [partialD, (hasFDerivAt_sobValue s d u x).fderiv, sobGradient_apply]
  simp [sum_apply, smul_apply, axis, EuclideanSpace.proj, PiLp.single_apply]

theorem sobValue_smooth (s d : ℕ) (u : Sob (s+1) d) : ContDiff ℝ s (⇑(sobValue s d u)) := by
  induction s generalizing d with
  | zero => exact contDiff_zero.mpr (sobValue 0 d u).continuous
  | succ s ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_sobValue s d u x).differentiableAt, by simp, ?_⟩
    rw [funext (fderiv_partialD _)]
    refine ContDiff.sum fun i _ => ?_
    rw [sobValue_deriv]
    exact (ih _ _).smul contDiff_const

end QG.Geometry
