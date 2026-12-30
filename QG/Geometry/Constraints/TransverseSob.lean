import QG.Geometry.Constraints.WeightedTT

/-! Transverse multipliers on the two weighted Sobolev spaces used by the data. -/

noncomputable section
open QG.ScalarModel
namespace QG.Geometry

def transverseSob (s d : ℕ) (i j : Axis) : Sob (s+3) d →L[ℝ] Sob (s+3) d :=
  match d with
  | 0 => kr i j • ContinuousLinearMap.id ℝ _ - lapInv (s+1) ∘L sobHess (s+1) i j
  | 1 => kr i j • ContinuousLinearMap.id ℝ _ -
      sobDeriv (s+3) 0 i ∘L lapInv (s+2) ∘L sobDeriv (s+2) 1 j
  | _ + 2 => 0

theorem dense_lap_offset (s : ℕ) {d : ℕ} (hd : d ≤ 2) :
    DenseRange (fun f : Test => includeTest s d (testLap f)) := by
  let F := forgetOrder s 2 s d
  have hF (f : Test) : F (includeTest s 2 f) = includeTest s d f := forgetOrder_test le_rfl hd f
  have hcomp : F ∘ includeTest s 2 = includeTest s d := funext hF
  have hDense : DenseRange F := DenseRange.of_comp (hcomp.symm ▸ dense_tests s d)
  simpa only [Function.comp_def, hF] using hDense.comp (dense_lap s) F.continuous

theorem transverseSob_test (s : ℕ) {d : ℕ} (hd : d ≤ 1) (i j : Axis) (f : Test) :
    transverseSob s d i j (includeTest (s+3) d (testLap f)) =
      includeTest (s+3) d (kr i j • testLap f - testD i (testD j f)) := by
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · have hdij : testD i (testD j (testLap f)) = testLap (testD i (testD j f)) :=
      testLap_commutes [i, j] f
    simp only [transverseSob, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, sobHess_test, hdij,
      lapInv_test, map_sub, map_smul]
  · have hdj : testD j (testLap f) = testLap (testD j f) := testLap_commutes [j] f
    have htest : lapInv (s+2) (includeTest (s+2) (1+1) (testLap (testD j f))) =
        includeTest (s+3+1) 0 (testD j f) := lapInv_test (s+2) (testD j f)
    simp only [transverseSob, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, sobDeriv_test, hdj,
      htest, map_sub, map_smul]

theorem transverseSob_symm (s : ℕ) {d : ℕ} (hd : d ≤ 1) (i j : Axis) :
    transverseSob s d i j = transverseSob s d j i := by
  apply ContinuousLinearMap.ext
  intro v
  refine (dense_lap_offset (s+3) (hd.trans (by decide))).induction_on v
    (isClosed_eq (transverseSob s d i j).continuous (transverseSob s d j i).continuous) ?_
  intro f
  rw [transverseSob_test s hd i j, transverseSob_test s hd j i, testD_comm f i j]
  simp only [kr, eq_comm (a := i) (b := j)]

private theorem transverse_kr_sum {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (i : Axis) (u : Axis → F) : (∑ j, kr i j • u j) = u i := by
  simp [kr, ite_smul, eq_comm (a := i)]

theorem transverseSob_reproduce {s d : ℕ} (hd : d ≤ 1) (u : Axis → Sob (s+3) d)
    (hu : ∀ x, ∑ j, partialD (sobValue (s+2) d (u j)) j x = 0) (i : Axis) :
    ∑ j, transverseSob s d i j (u j) = u i := by
  have hdiv : (∑ j, sobDeriv (s+2) d j (u j)) = 0 := by
    apply sobValue_ext
    intro x
    simpa only [map_sum, BoundedContinuousFunction.sum_apply, ← sobValue_deriv, map_zero,
      show (0 : BoundedField) x = 0 from rfl] using hu x
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · simp only [transverseSob, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, sobHess,
      Finset.sum_sub_distrib, transverse_kr_sum, ← map_sum, hdiv, map_zero, sub_zero]
  · simp only [transverseSob, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      Finset.sum_sub_distrib, transverse_kr_sum, ← map_sum, hdiv, map_zero, sub_zero]

end QG.Geometry
