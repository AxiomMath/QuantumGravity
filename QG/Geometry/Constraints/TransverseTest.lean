import QG.Geometry.Constraints.FieldSpaces

/-! Differential construction of transverse traceless Schwartz tests. -/

noncomputable section

namespace QG.Geometry
open ScalarModel

def transverseTest (i j : Axis) (f : Test) : Test :=
  kr i j • testLap f - testD i (testD j f)

private theorem transverseTest_symm (i j : Axis) (f : Test) :
    transverseTest i j f = transverseTest j i f := by
  simp only [transverseTest]
  rw [show kr i j = kr j i by simp only [kr, eq_comm (a := i) (b := j)], testD_comm f i j]

private theorem testD_transverseTest (a i j : Axis) (f : Test) :
    testD a (transverseTest i j f) = transverseTest i j (testD a f) := by
  have hLap : testD a (testLap f) = testLap (testD a f) := testLap_commutes [a] f
  simp only [transverseTest, map_sub, map_smul, hLap]
  rw [testD_comm (testD j f) a i, testD_comm f a j]

private theorem testLap_transverseTest (i j : Axis) (f : Test) :
    testLap (transverseTest i j f) = transverseTest i j (testLap f) := by
  have hLap : testD i (testD j (testLap f)) = testLap (testD i (testD j f)) :=
    testLap_commutes [i, j] f
  simp only [transverseTest, map_sub, map_smul, hLap]

private theorem transverseTest_comm (i j k l : Axis) (f : Test) :
    transverseTest i j (transverseTest k l f) = transverseTest k l (transverseTest i j f) := by
  calc
    _ = kr i j • transverseTest k l (testLap f) - transverseTest k l (testD i (testD j f)) := by
      change (kr i j • testLap (transverseTest k l f) -
        testD i (testD j (transverseTest k l f))) = _
      rw [testLap_transverseTest, testD_transverseTest, testD_transverseTest]
    _ = _ := by
      simp only [transverseTest, map_sub, map_smul]
      module

private theorem testLap_sum (f : Test) : testLap f = ∑ i, testD i (testD i f) := by
  simp only [testLap, sum_apply, ContinuousLinearMap.comp_apply]

private theorem sum_kr_test (k : Axis) (f : Axis → Test) : (∑ i, kr i k • f i) = f k := by
  simp only [kr, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Each column of the differential operator has zero divergence. -/
private theorem transverseTest_div (k : Axis) (f : Test) :
    (∑ i, testD i (transverseTest i k f)) = 0 := by
  have hLap : testD k (testLap f) = testLap (testD k f) := testLap_commutes [k] f
  simp only [transverseTest, map_sub, map_smul, Finset.sum_sub_distrib, sum_kr_test,
    ← testLap_sum, hLap, sub_self]

private theorem transverseTest_contract (k l : Axis) (f : Test) :
    (∑ i, transverseTest i k (transverseTest i l f)) = testLap (transverseTest k l f) := by
  have he (i : Axis) : transverseTest i k (transverseTest i l f) =
      kr i k • testLap (transverseTest i l f) - testD k (testD i (transverseTest i l f)) := by
    change (kr i k • testLap (transverseTest i l f) -
      testD i (testD k (transverseTest i l f))) = _
    rw [testD_comm (transverseTest i l f) i k]
  simp only [he, Finset.sum_sub_distrib, sum_kr_test, ← map_sum, transverseTest_div, map_zero, sub_zero]

private theorem transverseTest_trace (f : Test) :
    (∑ i, transverseTest i i f) = (2 : ℝ) • testLap f := by
  simp only [transverseTest, kr, ite_true, one_smul, Finset.sum_sub_distrib, ← testLap_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, three_nsmul, two_smul]
  abel

theorem transverseBlock_mem (k l : Axis) (f : Test) :
    (fun i j => (2 : ℝ)⁻¹ • (transverseTest i k (transverseTest j l f) +
      transverseTest i l (transverseTest j k f) -
      transverseTest i j (transverseTest k l f))) ∈ transverseTraceless := by
  refine Submodule.subset_span ⟨?_, ?_, ?_⟩
  · intro i j
    dsimp only
    rw [transverseTest_comm j k i l, transverseTest_comm j l i k,
      transverseTest_symm j i, add_comm (transverseTest i l (transverseTest j k f))]
  · intro x
    have ht : (∑ i, (2 : ℝ)⁻¹ • (transverseTest i k (transverseTest i l f) +
        transverseTest i l (transverseTest i k f) -
        transverseTest i i (transverseTest k l f))) = 0 := by
      rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        transverseTest_contract, transverseTest_contract, transverseTest_trace,
        transverseTest_symm l k, two_smul, sub_self, smul_zero]
    simpa only [sum_apply, FunLike.coe_zero, Pi.zero_apply] using
      congrArg (fun g : Test => g x) ht
  · intro j x
    have hd : (∑ i, testD i ((2 : ℝ)⁻¹ • (transverseTest i k (transverseTest j l f) +
        transverseTest i l (transverseTest j k f) -
        transverseTest i j (transverseTest k l f)))) = 0 := by
      simp only [map_smul, map_sub, map_add, ← Finset.smul_sum, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, transverseTest_div, add_zero, sub_self, smul_zero]
    simpa only [sum_apply, testD_apply, FunLike.coe_zero, Pi.zero_apply] using
      congrArg (fun g : Test => g x) hd

def transverseBlock (k l : Axis) (f : Test) : TT :=
  ⟨_, transverseBlock_mem k l f⟩

theorem transverseBlock_apply (k l : Axis) (f : Test) (i j : Axis) :
    (transverseBlock k l f).val i j =
      (2 : ℝ)⁻¹ • (transverseTest i k (transverseTest j l f) +
        transverseTest i l (transverseTest j k f) -
        transverseTest i j (transverseTest k l f)) := rfl

end QG.Geometry
