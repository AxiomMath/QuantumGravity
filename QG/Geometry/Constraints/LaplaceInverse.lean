import QG.Geometry.Constraints.SobOperators
import QG.Geometry.Constraints.WeightedHessian
import QG.Geometry.Constraints.GradientL4
import QG.Geometry.Constraints.DenseLap

/-! The all-order inverse at β = −3/4. At order one the weighted
gradient interpolation absorbs the commutator in the Hessian estimate.
Higher orders require only commuting flat derivatives and induction.
The dense Laplacian range then gives surjectivity in the completion. -/

noncomputable section
open MeasureTheory
namespace QG.Geometry
open ScalarModel

private theorem hardy_component (f : Test) :
    componentNorm 0 f ≤ (16 / 3 : ℝ) * componentNorm 2 (testLap f) := by
  rw [componentNorm_zero, componentNorm_eq, testLap_apply]
  simp_rw [bracket_sq]
  exact hardyL4 f

private theorem gradient_component (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Test) (i : Axis),
      componentNorm 1 (testD i f) ≤
        ε * componentNorm 2 (testD i (testD i f)) + C * componentNorm 0 f := by
  obtain ⟨C, hC, h⟩ := gradientL4 ε hε
  refine ⟨C, hC, fun f i => ?_⟩
  rw [componentNorm_zero, componentNorm_eq, componentNorm_eq]
  simp_rw [bracket_sq, pow_one]
  exact h f i

theorem testLap_order_one :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Test,
      ‖includeTest 1 0 f‖ ≤ C * componentNorm 2 (testLap f) := by
  obtain ⟨K, hK, hess⟩ := weighted_hessian 0
  obtain ⟨C, hC, grad⟩ := gradient_component (1 / (6*K)) (by positivity)
  refine ⟨12 + 12*C, by positivity, fun f => ?_⟩
  let X := ‖includeTest 1 0 f‖
  let F := componentNorm 0 f
  let L := componentNorm 2 (testLap f)
  have hX : 0 ≤ X := norm_nonneg _
  have hL : 0 ≤ L := componentNorm_nonneg _ _
  have hF : F ≤ 16/3 * L := hardy_component f
  have hsum : ∑ i : Axis, componentNorm 1 (testD i f) ≤ 3 * X := by
    have h (i : Axis) : componentNorm 1 (testD i f) ≤ X :=
      derivative_le_norm 1 0 f (a := [i]) (by simp)
    simpa [Axis] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  have hgrad (i : Axis) : componentNorm 1 (testD i f) ≤ (L + F + 3 * X) / 6 + C * F := by
    refine (grad f i).trans (add_le_add ?_ le_rfl)
    calc
      _ ≤ 1 / (6*K) * (K * (L + F + 3 * X)) :=
        mul_le_mul_of_nonneg_left ((hess f i i).trans
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum) hK.le)) (by positivity)
      _ = _ := by field_simp
  have h : X ≤ X/2 + (6+6*C) * L := by
    refine includeTest_norm_le (by positivity) ?_
    intro a ha
    match a with
    | [] =>
      change F ≤ _
      linarith [mul_nonneg hC.le hL]
    | [i] =>
      change componentNorm 1 (testD i f) ≤ _
      linarith [hgrad i, mul_le_mul_of_nonneg_left hF hC.le, mul_nonneg hC.le hL]
    | _ :: _ :: _ => simp at ha
  change X ≤ (12 + 12*C) * L
  linarith

private theorem increase_order (s : ℕ) {K : ℝ} (hK : 0 < K)
    (h : ∀ f : Test, ‖includeTest (s+1) 0 f‖ ≤ K * ‖includeTest s 2 (testLap f)‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Test,
      ‖includeTest (s+2) 0 f‖ ≤ C * ‖includeTest s 2 (testLap f)‖ := by
  obtain ⟨C, hC, hess⟩ := weighted_hessian s
  refine ⟨K + C * (1 + 4*K), by positivity, fun f => ?_⟩
  let L := ‖includeTest s 2 (testLap f)‖
  have hL : 0 ≤ L := norm_nonneg _
  have lower (a : List Axis) (ha : a.length ≤ s+1) :
      componentNorm a.length (testDerivatives a f) ≤ K * L := by
    simpa only [Nat.zero_add] using (derivative_le_norm (s+1) 0 f ha).trans (h f)
  refine includeTest_norm_le (by positivity) fun a ha => ?_
  rw [Nat.zero_add]
  by_cases hl : a.length ≤ s+1
  · exact (lower a hl).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) hL)
  obtain _ | ⟨i, _ | ⟨j, b⟩⟩ := a
  · simp at hl
  · simp at hl
  have hb : b.length = s := by simp only [List.length_cons] at ha hl; omega
  let g := testDerivatives b f
  have hg : componentNorm s g ≤ K * L := hb ▸ lower b (by omega)
  have hg' (k : Axis) : componentNorm (s+1) (testD k g) ≤ K * L := by
    have he := lower (k :: b) (by simp [hb])
    rw [List.length_cons, hb] at he
    exact he
  have hd : ∑ k : Axis, componentNorm (s+1) (testD k g) ≤ 3 * (K * L) := by
    simpa [Axis] using Finset.sum_le_sum (s := Finset.univ) (fun k _ => hg' k)
  have ht : componentNorm (s+2) (testLap g) ≤ L := by
    have he := derivative_le_norm s 2 (testLap f) (a := b) hb.le
    rw [hb, Nat.add_comm 2, testLap_commutes] at he
    exact he
  rw [List.length_cons, List.length_cons, hb]
  refine (hess g i j).trans ((mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add ht hg) hd) hC.le).trans ?_)
  change C * (L + K * L + 3 * (K * L)) ≤ _ * L
  linarith only [mul_nonneg hK.le hL]

/-- Estimate uniform on real Schwartz data, with constants depending only on s. -/
theorem testLap_estimate (s : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Test,
      ‖includeTest (s+2) 0 f‖ ≤ C * ‖includeTest s 2 (testLap f)‖ := by
  induction s with
  | zero =>
    obtain ⟨K, hK, h⟩ := testLap_order_one
    exact increase_order 0 hK fun f => (h f).trans
      (mul_le_mul_of_nonneg_left (component_le_norm _ _ _) hK.le)
  | succ s ih =>
    obtain ⟨K, hK, h⟩ := ih
    exact increase_order (s+1) hK fun f => (h f).trans
      (mul_le_mul_of_nonneg_left (includeTest_norm_mono (Nat.le_succ s) le_rfl _) hK.le)

def lapInv (s : ℕ) : Sob s 2 →L[ℝ] Sob (s+2) 0 :=
  (includeTest (s+2) 0).toLinearMap.extendOfNorm (includeTest s 2 ∘L testLap).toLinearMap

theorem lapInv_test (s : ℕ) (f : Test) :
    lapInv s (includeTest s 2 (testLap f)) = includeTest (s+2) 0 f := by
  apply LinearMap.extendOfNorm_eq (dense_lap s)
  obtain ⟨C, _, h⟩ := testLap_estimate s
  exact ⟨C, h⟩

theorem lapInv_sobLap (s : ℕ) (u : Sob (s+2) 0) : lapInv s (sobLap s 0 u) = u := by
  refine (dense_tests (s+2) 0).induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  rw [sobLap_test, lapInv_test]

theorem sobLap_lapInv (s : ℕ) (v : Sob s 2) : sobLap s 0 (lapInv s v) = v := by
  refine (dense_lap s).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro f
  rw [lapInv_test, sobLap_test]

def laplaceEquiv (s : ℕ) : Sob (s+2) 0 ≃L[ℝ] Sob s 2 :=
  ContinuousLinearEquiv.equivOfInverse (sobLap s 0) (lapInv s)
    (lapInv_sobLap s) (sobLap_lapInv s)

end QG.Geometry
