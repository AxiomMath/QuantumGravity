import QG.Geometry.Constraints.FlatFactors

/-! The leading polarized integral is jointly continuous on Schwartz
labels. No metric, chart or finite span enters its construction. -/

noncomputable section
open MeasureTheory
open scoped BoundedContinuousFunction
namespace QG.Geometry
open ScalarModel

variable {j : ℕ} {c : Constants}

def tensorEntry (i j : Axis) : Slice →L[ℝ] Test where
  toFun z := z.1.val i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))

def baseSlot (c : Constants) : SourceTensor → List Axis → Label →L[ℝ] Test
  | .ricci, [i,j] =>
    (-c.kappa / 2) • ((∑ k, testD k ∘L testD k) ∘L tensorEntry i j ∘L
      ContinuousLinearMap.fst ℝ Slice Slice)
  | .curvature, [i,j] =>
    (c.gamma / c.kappa) • (tensorEntry i j ∘L ContinuousLinearMap.snd ℝ Slice Slice)
  | .velocity, [] =>
    ContinuousLinearMap.snd ℝ TT Test ∘L ContinuousLinearMap.snd ℝ Slice Slice
  | .gradient, [i] =>
    testD i ∘L ContinuousLinearMap.snd ℝ TT Test ∘L ContinuousLinearMap.fst ℝ Slice Slice
  | _, _ => 0

theorem baseSlot_apply (c : Constants) (a : SourceTensor) (l : List Axis) (z : Label) :
    ⇑(baseSlot c a l z) = flatBase c z a l := by
  cases a <;> rcases l with _ | ⟨i, _ | ⟨j, _ | l⟩⟩ <;> try rfl
  · funext x
    change -c.kappa / 2 * (∑ k, testD k ∘L testD k) (z.1.1.val i j) x =
      -c.kappa * grad2 (z.1.1.val i j) x / 2
    rw [sum_apply, sum_apply]
    change -c.kappa / 2 * grad2 (z.1.1.val i j) x = _
    ring
  · funext x
    change c.gamma / c.kappa * z.2.1.val i j x = c.gamma * z.2.1.val i j x / c.kappa
    ring

def flatSlot (c : Constants) (a : SourceTensor) : ℕ → List Axis → Label →L[ℝ] Test
  | 0, l => baseSlot c a l
  | _+1, [] => 0
  | k+1, i :: l => testD i ∘L flatSlot c a k l

theorem flatSlot_apply (c : Constants) (a : SourceTensor) (k : ℕ) (l : List Axis) (z : Label) :
    ⇑(flatSlot c a k l z) = flatDeriv^[k] (flatBase c z a) l := by
  induction k generalizing l with
  | zero => exact baseSlot_apply ..
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    cases l with
    | nil => rfl
    | cons i l => exact congrArg (partialD · i) (ih l)

def boundedSlot (c : Constants) (b : FactorArgs) : Label →L[ℝ] BoundedField :=
  SchwartzMap.toBoundedContinuousFunctionCLM ℝ Space3 ℝ ∘L
    weightTest (7/4) ∘L flatSlot c b.1.field b.1.derivatives b.2

theorem boundedSlot_apply (c : Constants) (b : FactorArgs) (z : Label) (x : Space3) :
    weight 7 x * boundedSlot c b z x = flatFactor c z b x := by
  change weight 7 x * weightTest (7/4) (flatSlot c b.1.field b.1.derivatives b.2 z) x = _
  rw [weightTest_apply, flatSlot_apply, weight, ← mul_assoc, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
  norm_num [flatFactor]

theorem weight_mul (d j : ℕ) (x : Space3) : weight (d*j) x = weight d x ^ j := by
  induction j with
  | zero => simp
  | succ _ ih => rw [Nat.mul_succ, weight_add, ih, pow_succ]

def boundedContraction (c : Constants) (ν : Contraction j) :
    Label [×j]→L[ℝ] BoundedField :=
  ∑ a : Assignment ν, pairWeight ν a 1 •
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin j) BoundedField).compContinuousLinearMap
      (fun i => boundedSlot c (factorAt ν a i))

theorem weighted_contraction (c : Constants) (ν : Contraction j) (v : Fin j → Label) (x : Space3) :
    weight (7*j) x * boundedContraction c ν v x = flatDensity c ν x v := by
  simp only [boundedContraction, sum_apply, smul_apply, smul_eq_mul,
    BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, BoundedContinuousFunction.prod_apply,
    weight_mul, flatDensity, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [← boundedSlot_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

def flatIntegral (c : Constants) (ν : Contraction j) (hj : 2 ≤ j) :
    Label [×j]→L[ℝ] ℝ :=
  (testIntegral (weight_integrable (show 12 < 7*j by omega))).compContinuousMultilinearMap
    (boundedContraction c ν)

theorem flat_integral (c : Constants) (ν : Contraction j) (hj : 2 ≤ j) (v : Fin j → Label) :
    Integrable (fun x => flatDensity c ν x v) ∧
      (∫ x, flatDensity c ν x v) = flatIntegral c ν hj v := by
  simp_rw [← weighted_contraction]
  exact ⟨integrable_bounded (weight_integrable (by omega)) _, rfl⟩

namespace PlaneBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {C : Chart c} {L : E →ₗ[ℝ] Label} (H : PlaneBounds C L)
include H

theorem integrated_polarization (ν : Contraction j) (hj : 2 ≤ j) (v : Fin j → E) :
    iteratedFDeriv ℝ j (fun y => ∫ x, ν.density C (L y) x) 0 v =
      ∑ σ : Equiv.Perm (Fin j), flatIntegral c ν hj (fun i => L (v (σ i))) := by
  rw [H.flat_polarized ν hj, integral_finsetSum _ (fun σ _ => (flat_integral c ν hj
    (fun i => L (v (σ i)))).1)]
  exact Finset.sum_congr rfl fun _ _ => (flat_integral ..).2

theorem diagonal_coefficient (ν : Contraction j) (hj : 2 ≤ j) (z : E) :
    iteratedDeriv j (fun t : ℝ => ∫ x, ν.density C (L (t • z)) x) 0 / j.factorial =
      flatIntegral c ν hj (fun _ => L z) := by
  rw [iteratedDeriv_ray (H.integral ν hj).2, H.integrated_polarization ν hj,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (by positivity)]

end PlaneBounds
end QG.Geometry
