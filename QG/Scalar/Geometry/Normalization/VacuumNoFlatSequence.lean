import QG.Scalar.Geometry.Normalization.VacuumNormalizedTaylor
import QG.Scalar.Geometry.Normalization.VacuumNormalizedHessian
import QG.Scalar.Geometry.Normalization.VacuumHessianDefect
import QG.Scalar.Geometry.Normalization.VacuumCartesianJets
import Mathlib.Analysis.Normed.Ring.Lemmas

/-! Positive-point normalizations of scalar vacua cannot have a
fourth derivative tending locally uniformly to zero. -/

noncomputable section

open Filter Set Metric
open scoped ContDiff Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

private theorem grad2_partial_eq_sum {h : Function3} (hh : ContDiff ℝ 3 h) (a : Axis) :
    partialD (grad2 h) a = fun y => ∑ i, partialD (partialD (partialD h i) i) a y := by
  funext y
  unfold grad2
  exact partialD_sum Finset.univ (fun i _ =>
    (partialD_smooth (m := 1) (partialD_smooth (m := 2) hh i) i).differentiable one_ne_zero y) a

private theorem grad2_partial₂_eq_sum {h : Function3} (hh : ContDiff ℝ 4 h) (a b : Axis)
    (y : Space3) : partialD (partialD (grad2 h) a) b y =
      ∑ i, partialD (partialD (partialD (partialD h i) i) a) b y := by
  rw [grad2_partial_eq_sum (hh.of_le (by decide))]
  refine partialD_sum Finset.univ (fun i _ => ?_) b
  have hs := partialD_smooth (m := 1) (partialD_smooth (m := 2) (partialD_smooth (m := 3) hh i) i) a
  exact hs.differentiable one_ne_zero y

/-- The blow-up obstruction uses the twice-differentiated scalar
equation at the origins rather than a limit of the full profiles. -/
theorem normalized_vacuum_fourth_not_locally_zero {H : ℕ → Function3}
    (hS : ∀ n, ContDiff ℝ 4 (H n)) (hN : ∀ n x, 0 ≤ H n x)
    (h0 : ∀ n, H n 0 = 1) (hTr : ∀ n, grad2 (H n) 0 = 1)
    (he : ∀ n x, 3 * (∑ i, (partialD (H n) i x)^2) - 4 * H n x * grad2 (H n) x = 0)
    (h4 : ∀ R δ : ℝ, 0 < R → 0 < δ → ∀ᶠ n in atTop,
      ∀ y ∈ closedBall (0 : Space3) R, ‖iteratedFDeriv ℝ 4 (H n) y‖ ≤ δ) :
    False := by
  let A (n : ℕ) : Mat3 := Matrix.of fun i j => partialD (partialD (H n) i) j 0
  let D (n : ℕ) := fderiv ℝ (fderiv ℝ (H n)) (0 : Space3)
  let L (n : ℕ) (i : Axis) := partialD (H n) i 0
  have hA (n : ℕ) (i j : Axis) : D n (axis i) (axis j) = A n j i :=
    (partialD₂_eq_fderiv₂_apply ((hS n).of_le (by decide)) j i 0).symm
  have hSym (n : ℕ) : (A n).transpose = A n := by
    ext i j
    exact congrFun (partialD_comm ((hS n).of_le (by decide)) j i) 0
  have hTrA (n : ℕ) : (A n).trace = 1 := hTr n
  have hAbs (n : ℕ) (i : Axis) : ‖L n i‖ ≤ 2 := by
    have hi := Finset.single_le_sum (f := fun j => (L n j)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
    have hEq := he n 0
    rw [h0 n, hTr n] at hEq
    change 3 * (∑ j, (L n j)^2) - 4 * 1 * 1 = 0 at hEq
    exact abs_le_of_sq_le_sq (by linarith only [hi, hEq]) (by norm_num)
  have hDiag (n : ℕ) (v : Space3) : originDirectionalJet 2 (H n) v = D n v v :=
    iteratedFDeriv_two_apply _ _ _
  have hLo (v : Space3) : ∀ᶠ n in atTop, -4 ≤ D n v v := by
    filter_upwards [normalized_originTaylor_odd_le hS hN h0 h4 v zero_lt_one] with n hn
    rw [hDiag] at hn
    linarith only [(norm_nonneg _).trans hn]
  have hLoDiag : ∀ᶠ n in atTop, ∀ i, -4 ≤ A n i i :=
    eventually_all.2 fun i => (hLo (axis i)).mono fun n hn => hA n i i ▸ hn
  have hLoPlus : ∀ᶠ n in atTop, ∀ i j, -4 ≤ D n (axis i + axis j) (axis i + axis j) :=
    eventually_all.2 fun i => eventually_all.2 fun j => hLo (axis i + axis j)
  have hLoMinus : ∀ᶠ n in atTop, ∀ i j, -4 ≤ D n (axis i - axis j) (axis i - axis j) :=
    eventually_all.2 fun i => eventually_all.2 fun j => hLo (axis i - axis j)
  have hB : ∀ᶠ n in atTop, ∀ i j, ‖A n i j‖ ≤ (11 : ℝ) := by
    filter_upwards [hLoDiag, hLoPlus, hLoMinus] with n hd hp hm
    have hu (i : Axis) : A n i i ≤ 9 := by
      have ht := hTrA n
      change (∑ j, A n j j) = 1 at ht
      rw [Fin.sum_univ_three] at ht
      fin_cases i
      · change A n 0 0 ≤ 9
        linarith only [ht, hd 1, hd 2]
      · change A n 1 1 ≤ 9
        linarith only [ht, hd 0, hd 2]
      · change A n 2 2 ≤ 9
        linarith only [ht, hd 0, hd 1]
    intro i j
    have hEq : A n j i = A n i j := congrFun (congrFun (hSym n) i) j
    have hpi := hp i j
    have hmi := hm i j
    simp only [map_add, _root_.add_apply, hA] at hpi
    simp only [map_sub, _root_.sub_apply, hA] at hmi
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [hpi, hmi, hEq, hu i, hu j]
  have hL (v : Space3) (n : ℕ) :
      ‖originDirectionalJet 1 (H n) v‖ ≤ ∑ i, ‖v i‖ * 2 := by
    have hLin : originDirectionalJet 1 (H n) v = ∑ i, v i * L n i := by
      rw [originDirectionalJet, iteratedFDeriv_one_apply]
      change fderiv ℝ (H n) 0 v = _
      nth_rw 1 [← axis_sum v]
      simp only [map_sum, map_smul, smul_eq_mul]
      rfl
    rw [hLin]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hAbs n i) (norm_nonneg _))
  have hQ (v : Space3) : ∀ᶠ n in atTop,
      ‖originDirectionalJet 2 (H n) v‖ ≤ ∑ i, ‖v i‖ * (∑ j, ‖v j‖ * 11) := by
    filter_upwards [hB] with n hn
    have hInner (i : Axis) : D n (axis i) v = ∑ j, v j * A n j i := by
      nth_rw 1 [← axis_sum v]
      simp only [map_sum, map_smul, smul_eq_mul, hA]
    have hQuad : D n v v = ∑ i, v i * ∑ j, v j * A n j i := by
      nth_rw 1 [← axis_sum v]
      simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul, hInner]
    rw [hDiag, hQuad]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hn j i) (norm_nonneg _))) (norm_nonneg _)
  have hCubic (v : Space3) : Tendsto (fun n => originDirectionalJet 3 (H n) v) atTop (𝓝 0) :=
    normalized_origin_cubic_tendsto_zero hS hN h0 h4 v (by positivity)
      (.of_forall (hL v)) (hQ v)
  have hC₃ (m : Fin 3 → Space3) :
      Tendsto (fun n => iteratedFDeriv ℝ 3 (H n) 0 m) atTop (𝓝 0) := by
    let a := m 0
    let b := m 1
    let c := m 2
    have hm : m = ![a, b, c] := by funext i; fin_cases i <;> rfl
    have hlim := (((((((hCubic (a + b + c)).sub (hCubic (a + b))).sub (hCubic (a + c))).sub
      (hCubic (b + c))).add (hCubic a)).add (hCubic b)).add (hCubic c)).div_const 6
    simp only [sub_zero, add_zero, zero_div] at hlim
    refine hlim.congr fun n => ?_
    rw [hm]
    have ht := third_frechet_polarization ((hS n).of_le (by decide)) 0 a b c
    dsimp only [originDirectionalJet] at *
    exact (div_eq_iff (by norm_num : (6 : ℝ) ≠ 0)).2 (by linarith only [ht])
  have hP₃ (i j k : Axis) : Tendsto (fun n => partialD (partialD (partialD (H n) i) j) k 0)
      atTop (𝓝 0) :=
    (hC₃ _).congr fun n => (partialD₃_eq_frechet ((hS n).of_le (by decide)) i j k 0).symm
  have hF₄ : Tendsto (fun n => ‖iteratedFDeriv ℝ 4 (H n) 0‖) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [h4 1 (δ / 2) (by norm_num) (by positivity)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (hn 0 (mem_closedBall_self (by norm_num))).trans_lt (by linarith)
  have hP₄ (i j k l : Axis) :
      Tendsto (fun n => partialD (partialD (partialD (partialD (H n) i) j) k) l 0)
        atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hF₄
      (.of_forall fun _ => norm_nonneg _)
      (.of_forall fun n => norm_partialD₄_le_norm_frechet (hS n) i j k l 0)
  have hD₁ (i : Axis) : Tendsto (fun n => partialD (grad2 (H n)) i 0) atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ fun k _ => hP₃ k k i
    simp only [Finset.sum_const_zero] at h
    exact h.congr fun n => congrFun (grad2_partial_eq_sum ((hS n).of_le (by decide)) i) 0 |>.symm
  have hD₂ (i j : Axis) :
      Tendsto (fun n => partialD (partialD (grad2 (H n)) i) j 0) atTop (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ fun k _ => hP₄ k k i j
    simp only [Finset.sum_const_zero] at h
    exact h.congr fun n => (grad2_partial₂_eq_sum (hS n) i j 0).symm
  have hMul {w : ℕ → ℝ} (hw : Tendsto w atTop (𝓝 0)) (i : Axis) :
      Tendsto (fun n => w n * L n i) atTop (𝓝 0) :=
    Filter.Tendsto.zero_mul_isBoundedUnder_le (g := fun n : ℕ => L n i) hw
      (isBoundedUnder_of ⟨2, fun n => hAbs n i⟩)
  refine vacuum_normalized_hessian_defect_nonvanishing A hSym hTrA hB fun i j => ?_
  have hSum := tendsto_finsetSum Finset.univ fun k _ =>
    (hMul (hP₃ k i j) k).congr fun n => mul_comm _ _
  simp only [Finset.sum_const_zero] at hSum
  have hDef := (((hD₂ i j).add (hMul (hD₁ i) j)).add
    ((hMul (hD₁ j) i).congr fun n => mul_comm _ _)).const_mul (2 : ℝ) |>.sub
      (hSum.const_mul (3 : ℝ))
  simp only [add_zero, mul_zero, sub_zero] at hDef
  refine hDef.congr fun n => ?_
  have hEq := vacuum_hessian_defect (hS n) (he n) 0 i j
  change 3 * (A n * A n) i j - 2 * (A n).trace * A n i j = _ at hEq
  rw [hTrA n, h0 n, mul_one, one_mul] at hEq
  exact hEq.symm

end QG.Scalar.Geometry
