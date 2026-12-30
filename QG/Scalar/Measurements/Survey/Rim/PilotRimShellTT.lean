import QG.Scalar.Geometry.Dirichlet.WeakDerivatives
import QG.Geometry.Hamiltonian.FlatBulk
import QG.Geometry.Hamiltonian.FlatKinetic

/-! Weighted transverse-traceless cancellations on compact tests. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry
open MeasureTheory

open private tt_pair_pointwise from QG.Geometry.Hamiltonian.FlatKinetic

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1400000

/-- The derivative in a weighted gradient test of a compact TT row falls
only on the weight. -/
theorem rimShell_tt_weightedGradientRow (q : TT) (i : Axis)
    (hq : ∀ j, HasCompactSupport ⇑(q.val i j)) {w f : Function3}
    (hw : ContDiff ℝ 2 w) (hf : ContDiff ℝ 1 f) :
    (∫ x, ∑ j, w x * q.val i j x * partialD f j x) =
      -(∫ x, ∑ j, partialD w j x * q.val i j x * f x) := by
  let g (j : Axis) (x : Space3) := w x * q.val i j x
  have hg (j : Axis) : ContDiff ℝ 2 (g j) := hw.mul ((q.val i j).smooth 2)
  have hgc (j : Axis) : HasCompactSupport (g j) := (hq j).mul_left
  have h₁ (j : Axis) : Integrable (fun x => g j x * partialD f j x) :=
    ((hg j).continuous.mul (partialD_smooth (m := 0) hf j).continuous)
      |>.integrable_of_hasCompactSupport (hgc j).mul_right
  have h₂ (j : Axis) : Integrable (fun x => partialD (g j) j x * f x) :=
    ((partialD_smooth (m := 0) ((hg j).of_le (by norm_num)) j).continuous.mul hf.continuous)
      |>.integrable_of_hasCompactSupport ((hgc j).fderiv_apply ℝ (axis j)).mul_right
  have hp (x : Space3) : (∑ j, partialD (g j) j x * f x) =
      ∑ j, partialD w j x * q.val i j x * f x := by
    have he (j : Axis) : partialD (g j) j x * f x =
        partialD w j x * q.val i j x * f x + w x * partialD (q.val i j) j x * f x := by
      rw [show g j = fun x => w x * q.val i j x from rfl,
        partialD_mul ((hw.differentiable (by norm_num)) x) (SchwartzMap.differentiableAt _)]
      ring
    have hd : ∑ j, partialD (q.val i j) j x = 0 := by
      simpa only [(tt_spec q).1 i] using (tt_spec q).2.2 i x
    simp only [he, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hd,
      mul_zero, zero_mul, add_zero]
  change (∫ x, ∑ j, g j x * partialD f j x) = _
  rw [integral_finsetSum _ (fun j _ => h₁ j)]
  simp_rw [classical_test_ibp hf (hg _) (hgc _)]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun j _ => h₂ j)]
  simp_rw [hp]

/-- Only the gradient of the coefficient remains when the longitudinal
test is paired with compact TT data. -/
theorem rimShell_tt_weightedLongitudinal (q : TT) (hq : ∀ i j, HasCompactSupport ⇑(q.val i j))
    {w : Function3} (hw : ContDiff ℝ 2 w) {Y : Vector3} (hY : ∀ i, ContDiff ℝ 2 (Y i)) :
    (∫ x, w x * (∑ i, ∑ j, q.val i j x * longitudinal Y i j x)) =
      -2 * (∫ x, ∑ i, ∑ j, partialD w j x * q.val i j x * Y i x) := by
  have hs (x : Space3) : w x * (∑ i, ∑ j, q.val i j x * longitudinal Y i j x) =
      2 * ∑ i, ∑ j, w x * q.val i j x * partialD (Y i) j x := by
    rw [tt_pair_pointwise, gradientPair]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [(tt_spec q).1 j i]
    ring
  have h₁ (i j : Axis) :
      Integrable (fun x => w x * q.val i j x * partialD (Y i) j x) :=
    ((hw.continuous.mul (q.val i j).continuous).mul
      (partialD_smooth (m := 0) ((hY i).of_le (by norm_num)) j).continuous)
      |>.integrable_of_hasCompactSupport (hq i j).mul_left.mul_right
  have h₂ (i j : Axis) :
      Integrable (fun x => partialD w j x * q.val i j x * Y i x) :=
    (((partialD_smooth (m := 0) (hw.of_le (by norm_num)) j).continuous.mul
      (q.val i j).continuous).mul (hY i).continuous)
      |>.integrable_of_hasCompactSupport (hq i j).mul_left.mul_right
  simp_rw [hs, integral_const_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h₁ i j)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h₂ i j))]
  simp_rw [rimShell_tt_weightedGradientRow q _ (hq _) hw ((hY _).of_le (by norm_num)),
    Finset.sum_neg_distrib]
  ring

/-- The crossed configuration term has no derivatives of the compact
TT field after two integrations by parts. -/
theorem rimShell_tt_weightedCross (q : TT) (hq : ∀ i j, HasCompactSupport ⇑(q.val i j))
    {w : Function3} (hw : ContDiff ℝ 3 w) :
    (∫ x, w x * tensorCrossGradient q x) =
      ∫ x, ∑ i, ∑ j, ∑ k, partialD (partialD w j) k x * q.val i k x * q.val i j x := by
  let A (i k j : Axis) (x : Space3) :=
    w x * partialD (q.val i j) k x * partialD (q.val i k) j x
  let B (i k j : Axis) (x : Space3) :=
    partialD w j x * partialD (q.val i j) k x * q.val i k x
  let C (i j k : Axis) (x : Space3) :=
    partialD (partialD w j) k x * q.val i k x * q.val i j x
  have hw₂ : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hD (j : Axis) : ContDiff ℝ 2 (partialD w j) := partialD_smooth (m := 2) hw j
  have hQD (i j k : Axis) : ContDiff ℝ 2 (partialD (q.val i j) k) :=
    partialD_smooth (m := 2) ((q.val i j).smooth 3) k
  have hA (i k j : Axis) : Integrable (A i k j) :=
    ((hw.continuous.mul (hQD i j k).continuous).mul (hQD i k j).continuous)
      |>.integrable_of_hasCompactSupport
        (((hq i j).fderiv_apply ℝ (axis k)).mul_left.mul_right)
  have hB (i k j : Axis) : Integrable (B i k j) :=
    (((hD j).continuous.mul (hQD i j k).continuous).mul (q.val i k).continuous)
      |>.integrable_of_hasCompactSupport (hq i k).mul_left
  have hC (i j k : Axis) : Integrable (C i j k) :=
    (((partialD_smooth (m := 0) ((hD j).of_le (by norm_num)) k).continuous.mul
      (q.val i k).continuous).mul (q.val i j).continuous)
      |>.integrable_of_hasCompactSupport (hq i j).mul_left
  have he (x : Space3) :
      w x * tensorCrossGradient q x = ∑ i, ∑ k, ∑ j, A i k j x := by
    simp only [tensorCrossGradient, Finset.mul_sum, ← mul_assoc, A]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  have hFirst (i k : Axis) :
      (∫ x, ∑ j, A i k j x) = -(∫ x, ∑ j, B i k j x) := by
    have hs (j : Axis) : HasCompactSupport ⇑((ttD k q).val i j) := by
      change HasCompactSupport ⇑(testD k (q.val i j))
      rw [testD_apply]
      exact (hq i j).fderiv_apply ℝ (axis k)
    simpa only [A,B,ttD,testD_apply] using
      rimShell_tt_weightedGradientRow (ttD k q) i hs hw₂ ((q.val i k).smooth 1)
  have hSecond (i j : Axis) :
      (∫ x, ∑ k, B i k j x) = -(∫ x, ∑ k, C i j k x) := by
    have hterm (k : Axis) (x : Space3) :
        B i k j x = partialD w j x * q.val i k x * partialD (q.val i j) k x := by
      dsimp only [B]
      ring
    simp_rw [hterm]
    exact rimShell_tt_weightedGradientRow q i (hq i) (hD j) ((q.val i j).smooth 1)
  have hSwap (i : Axis) (x : Space3) :
      (∑ k, ∑ j, B i k j x) = ∑ j, ∑ k, B i k j x := Finset.sum_comm
  calc
    _ = ∑ i, ∑ k, ∫ x, ∑ j, A i k j x := by
      simp_rw [he]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ =>
        integrable_finsetSum _ (fun j _ => hA i k j)))]
      simp_rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun j _ => hA _ k j))]
    _ = -(∑ i, ∫ x, ∑ j, ∑ k, B i k j x) := by
      simp_rw [hFirst, Finset.sum_neg_distrib, ← integral_finsetSum _
        (fun k _ => integrable_finsetSum _ (fun j _ => hB _ k j)), hSwap]
    _ = _ := by
      simp_rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hB _ k j)),
        hSecond, Finset.sum_neg_distrib, neg_neg]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
        integrable_finsetSum _ (fun k _ => hC i j k)))]
      simp_rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hC _ j k))]


end QG.Scalar.Geometry.Dirichlet
