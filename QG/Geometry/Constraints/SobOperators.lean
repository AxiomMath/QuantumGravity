import QG.Geometry.Constraints.Sobolev
import QG.Geometry.Constraints.Hessian

/-! Derivative and inclusion maps on the completed spaces. These
operators are determined by their action on real Schwartz functions. -/

noncomputable section
open MeasureTheory
namespace QG.Geometry
open ScalarModel

variable {s d s' d' : ℕ}

theorem testD_commutes (i : Axis) (a : List Axis) (f : Test) :
    testDerivatives a (testD i f) = testD i (testDerivatives a f) := by
  induction a with
  | nil => rfl
  | cons j a ih =>
    change testD j (testDerivatives a (testD i f)) = _
    rw [ih, testD_comm]
    rfl

theorem testLap_commutes (a : List Axis) (f : Test) :
    testDerivatives a (testLap f) = testLap (testDerivatives a f) := by
  simp only [testLap, sum_apply, ContinuousLinearMap.comp_apply, map_sum, testD_commutes]

theorem testLap_le_norm (s d : ℕ) (f : Test) :
    ‖includeTest s (d+2) (testLap f)‖ ≤ 3 * ‖includeTest (s+2) d f‖ := by
  simp only [testLap, sum_apply, ContinuousLinearMap.comp_apply, map_sum]
  apply (norm_sum_le _ _).trans
  have h (i : Axis) : ‖includeTest s (d+2) (testD i (testD i f))‖ ≤
      ‖includeTest (s+2) d f‖ :=
    (testD_le_norm s (d+1) (testD i f) i).trans (testD_le_norm (s+1) d f i)
  simpa [Axis] using Finset.sum_le_sum (s := Finset.univ) fun i _ => h i

def sobDeriv (s d : ℕ) (i : Axis) : Sob (s+1) d →L[ℝ] Sob s (d+1) :=
  ((includeTest s (d+1) ∘L testD i).toLinearMap).extendOfNorm (includeTest (s+1) d).toLinearMap

theorem sobDeriv_test (s d : ℕ) (i : Axis) (f : Test) :
    sobDeriv s d i (includeTest (s+1) d f) = includeTest s (d+1) (testD i f) := by
  apply LinearMap.extendOfNorm_eq (dense_tests _ _)
  exact ⟨1, fun g => by rw [one_mul]; exact testD_le_norm s d g i⟩

def sobLap (s d : ℕ) : Sob (s+2) d →L[ℝ] Sob s (d+2) :=
  ∑ i, sobDeriv s (d+1) i ∘L sobDeriv (s+1) d i

theorem sobLap_test (s d : ℕ) (f : Test) :
    sobLap s d (includeTest (s+2) d f) = includeTest s (d+2) (testLap f) := by
  simp only [sobLap, sum_apply, ContinuousLinearMap.comp_apply, sobDeriv_test, testLap, map_sum]

def forgetOrder (s d s' d' : ℕ) : Sob s d →L[ℝ] Sob s' d' :=
  (includeTest s' d').toLinearMap.extendOfNorm (includeTest s d).toLinearMap

theorem forgetOrder_test (hs : s' ≤ s) (hd : d' ≤ d) (f : Test) :
    forgetOrder s d s' d' (includeTest s d f) = includeTest s' d' f := by
  apply LinearMap.extendOfNorm_eq (dense_tests _ _)
  exact ⟨1, fun g => by rw [one_mul]; exact includeTest_norm_mono hs hd g⟩

theorem forgetOrder_contracts (hs : s' ≤ s) (hd : d' ≤ d) (u : Sob s d) :
    ‖forgetOrder s d s' d' u‖ ≤ ‖u‖ := by
  refine (dense_tests s d).induction_on u (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro f
  rw [forgetOrder_test hs hd]
  exact includeTest_norm_mono hs hd f

theorem sobLap_comm (s d : ℕ) (i : Axis) (u : Sob (s+3) d) :
    sobDeriv s (d+2) i (sobLap (s+1) d u) =
      sobLap s (d+1) (sobDeriv (s+2) d i u) := by
  refine (dense_tests (s+3) d).induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  simp only [sobLap_test, sobDeriv_test]
  exact congrArg (includeTest s (d+3)) (testLap_commutes [i] f)

theorem sobDeriv_comm (s d : ℕ) (i j : Axis) (u : Sob (s+2) d) :
    sobDeriv s (d+1) i (sobDeriv (s+1) d j u) =
      sobDeriv s (d+1) j (sobDeriv (s+1) d i u) := by
  refine (dense_tests (s+2) d).induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  rw [sobDeriv_test, sobDeriv_test, sobDeriv_test, sobDeriv_test, testD_comm]

end QG.Geometry
