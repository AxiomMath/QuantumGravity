import QG.Scalar.Geometry.Dirichlet.RateSpace

/-! Rate estimates for the differentiated weak action. -/

noncomputable section
namespace QG.Scalar.Geometry.Dirichlet
open QG.Geometry QG.ScalarModel MeasureTheory

theorem rateTest_l2 (a : List Axis) (ha : a.length ≤ 2) (f : Test) :
    lpNorm (testDerivatives a f) 2 volume ≤ ‖includeRate f‖ := by
  have h := rateDerivativeL2_bound a ha (includeRate f)
  rw [rateDerivativeL2_test] at h
  change ‖(testDerivatives a f).toLp 2 volume‖ ≤ _ at h
  rw [SchwartzMap.norm_toLp] at h
  exact h

theorem rateTest_l6 (a : List Axis) (ha : a.length ≤ 1) (f : Test) :
    lpNorm (testDerivatives a f) 6 volume ≤ sobolevFactor * ‖includeRate f‖ := by
  let g := testDerivatives a f
  have hm (i : Axis) : MemLp (partialD g i) 2 volume := (testD i g).memLp 2 volume
  have hd (i : Axis) : lpNorm (partialD g i) 2 volume ≤ ‖includeRate f‖ :=
    rateTest_l2 (i :: a) (by simp; omega) f
  have hs : ∑ i : Axis, lpNorm (partialD g i) 2 volume ≤ 3 * ‖includeRate f‖ := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      using Finset.sum_le_sum (s := Finset.univ) fun i _ => hd i
  refine (sobolev_l6_of_memLp (g.smooth 1) hm (Or.inl (g.memLp 2 volume))).2.trans ?_
  refine (mul_le_mul_of_nonneg_left hs compactSobolevConstant_nonneg).trans_eq ?_
  unfold sobolevFactor
  ring

theorem rateTest_l3 (a : List Axis) (ha : a.length ≤ 1) (f : Test) :
    lpNorm (testDerivatives a f) 3 volume ≤ max 1 sobolevFactor * ‖includeRate f‖ := by
  apply (test_l3_interpolation _).trans
  rw [max_mul_of_nonneg _ _ (norm_nonneg _), one_mul]
  exact max_le_max (rateTest_l2 a (by omega) f) (rateTest_l6 a ha f)

end QG.Scalar.Geometry.Dirichlet
