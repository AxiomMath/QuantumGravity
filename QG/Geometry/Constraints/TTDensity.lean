import QG.Geometry.Constraints.TransverseSob
import QG.Geometry.Constraints.TransverseTest

/-! Density of the TT Schwartz labels in the imposed TT subspace.
Apply the two transverse factors to a dense set of bi-Laplacians.
Both denominators then cancel, so each approximant is Schwartz. -/

noncomputable section
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024
variable {s d : ℕ}

theorem dense_bilap (n : ℕ) (hd : d ≤ 2) :
    DenseRange (fun f : Test => includeTest n d (testLap (testLap f))) := by
  let F := forgetOrder n 2 n d ∘L sobLap n 0
  have he (f : Test) : F (includeTest (n+2) 0 f) = includeTest n d (testLap f) := by
    simp only [F, ContinuousLinearMap.comp_apply, sobLap_test, forgetOrder_test le_rfl hd]
  have hcomp : F ∘ includeTest (n+2) 0 = fun f => includeTest n d (testLap f) := funext he
  have hF : DenseRange F := DenseRange.of_comp (hcomp.symm ▸ dense_lap_offset n hd)
  simpa only [Function.comp_def, he] using
    hF.comp (dense_lap_offset (n+2) (show 0 ≤ 2 by decide)) F.continuous

private theorem transverse_twice (s : ℕ) (hd : d ≤ 1) (i j k l : Axis) (f : Test) :
    transverseSob s d i j (transverseSob s d k l
        (includeTest (s+3) d (testLap (testLap f)))) =
      includeTest (s+3) d (transverseTest i j (transverseTest k l f)) := by
  have hLap : testD k (testD l (testLap f)) = testLap (testD k (testD l f)) :=
    testLap_commutes [k, l] f
  have he : kr k l • testLap (testLap f) - testD k (testD l (testLap f)) =
      testLap (transverseTest k l f) := by
    rw [hLap, transverseTest, map_sub, map_smul]
  rw [transverseSob_test s hd, he, transverseSob_test s hd]
  rfl

private def ttBlock (k l : Axis) (u : Sob (s+3) d) : SobSlice (s+3) d :=
  let P := transverseSob s d
  (fun i j => (2 : ℝ)⁻¹ • (P i k (P j l u) + P i l (P j k u) - P i j (P k l u)), 0)

private theorem ttBlock_mem (hd : d ≤ 1) (k l : Axis) (u : Sob (s+3) d) :
    ttBlock k l u ∈ closure (Set.range (includeSlice (s+3) d)) := by
  have hc : Continuous (ttBlock (s := s) (d := d) k l) := by
    unfold ttBlock
    fun_prop
  refine (dense_bilap (s+3) (hd.trans (by decide))).induction_on u
    (isClosed_closure.preimage hc) ?_
  intro f
  apply subset_closure
  refine ⟨(transverseBlock k l f, 0), Prod.ext ?_ (map_zero (includeTest (s+3) d))⟩
  funext i j
  change includeTest (s+3) d ((transverseBlock k l f).val i j) = _
  simp only [transverseBlock_apply, map_smul, map_add, map_sub, ttBlock,
    transverse_twice s hd]

private theorem ttBlock_sum (hd : d ≤ 1) (M : Axis → Axis → Sob (s+3) d)
    (ht : TensorTT (fun i j => sobValue (s+2) d (M i j))) :
    ∑ k, ∑ l, ttBlock k l (M k l) = (M, 0) := by
  let P := transverseSob s d
  have hs (i j : Axis) : M i j = M j i := sobValue_ext _ _ (congrFun (ht.symm i j))
  have ht0 : (∑ i, M i i) = 0 := by
    apply sobValue_ext
    intro x
    rw [map_sum, BoundedContinuousFunction.sum_apply, map_zero]
    exact ht.trace x
  have hp (i j : Axis) : ∑ k, P i k (M k j) = M i j :=
    transverseSob_reproduce hd (fun k => M k j) (ht.div j) i
  have hp' (i j : Axis) : ∑ k, P i k (M j k) = M j i := by
    simp only [hs j, hp]
  have h₁ (i j : Axis) : (∑ k, ∑ l, P i k (P j l (M k l))) = M i j := by
    simp only [← map_sum, hp', hp]
  have h₂ (i j : Axis) : (∑ k, ∑ l, P i l (P j k (M k l))) = M i j := by
    rw [Finset.sum_comm]
    simp only [← map_sum, hp, hp']
    exact hs j i
  have h₃ (i j : Axis) : (∑ k, ∑ l, P i j (P k l (M k l))) = 0 := by
    simp only [← map_sum, hp', ht0, map_zero]
  apply Prod.ext
  · funext i j
    simp only [Prod.fst_sum, Finset.sum_apply, ttBlock, ← Finset.smul_sum,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    change (2 : ℝ)⁻¹ • ((∑ k, ∑ l, P i k (P j l (M k l))) +
      (∑ k, ∑ l, P i l (P j k (M k l))) - (∑ k, ∑ l, P i j (P k l (M k l)))) = _
    rw [h₁, h₂, h₃, sub_zero, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  · simp only [Prod.snd_sum, ttBlock, Finset.sum_const_zero]

theorem tt_slice_approx (hd : d ≤ 1) (X : SobSlice (s+3) d)
    (ht : TensorTT (fun i j => sobValue (s+2) d (X.1 i j))) :
    X ∈ closure (Set.range (includeSlice (s+3) d)) := by
  let T := (LinearMap.range (includeSlice (s+3) d).toLinearMap).topologicalClosure
  have hq : (X.1, 0) ∈ T := by
    rw [← ttBlock_sum hd X.1 ht]
    exact T.sum_mem fun k _ => T.sum_mem fun l _ => ttBlock_mem hd k l (X.1 k l)
  have hφ : (0, X.2) ∈ T := by
    have hc : Continuous (fun u : Sob (s+3) d => ((0, u) : SobSlice (s+3) d)) := by fun_prop
    refine (dense_tests (s+3) d).induction_on X.2
      ((Submodule.isClosed_topologicalClosure _).preimage hc) ?_
    intro f
    apply subset_closure
    refine ⟨(0, f), Prod.ext ?_ rfl⟩
    funext i j
    exact map_zero (includeTest (s+3) d)
  have h := T.add_mem hq hφ
  rw [Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta] at h
  exact h

/-- In particular the two decay weights in the data norm are approximated simultaneously. -/
theorem tt_approx {s : ℕ} (Z : FreeData (s+1)) (ht : (readData Z).IsTT) :
    Z ∈ closure (Set.range (includeLabel (s+1))) := by
  have hq := tt_slice_approx (s := s+1) (show 0 ≤ 1 by decide) Z.1 ht.1
  have hp := tt_slice_approx (s := s) (show 1 ≤ 1 by decide) Z.2 ht.2
  exact map_mem_closure₂ (f := Prod.mk) continuous_id hq hp
    (by rintro _ ⟨q, rfl⟩ _ ⟨p, rfl⟩; exact ⟨(q, p), rfl⟩)

end QG.Geometry
