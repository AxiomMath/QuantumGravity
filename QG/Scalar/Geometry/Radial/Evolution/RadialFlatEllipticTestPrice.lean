import QG.Scalar.Geometry.Dirichlet.EllipticTestPairing
import QG.Geometry.Constraints.Kernel

/-! Lebesgue L² Hessian estimates for compactly supported smooth data,
proved on the larger real Schwartz core. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry

open private transfer_testD sum_testLap from QG.Scalar.Geometry.Dirichlet.EllipticTestPairing

/-- Cartesian longitudinal divergence `Δ + grad div / 3` on tests. -/
def radialVectorLapTest (U : Axis → Test) (i : Axis) : Test :=
  testLap (U i) + (1 / 3 : ℝ) • testD i (∑ j, testD j (U j))

private theorem radial_hessian_test_identity (f : Test) :
    (∑ i, ∑ j, ‖scalarL2 (testD i (testD j f))‖ ^ 2) = ‖scalarL2 (testLap f)‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  calc
    _ = ∑ i, ∑ j, ⟪scalarL2 (testD j (testD j f)), scalarL2 (testD i (testD i f))⟫_ℝ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [transfer_testD (testD j f) (testD i (testD j f)) i,
        testD_comm f i j, testD_comm (testD i f) i j,
        transfer_testD (testD j f) (testD i (testD i f)) j]
    _ = _ := by
      simp_rw [← sum_inner, ← map_sum, sum_testLap]
      rw [← inner_sum, ← map_sum, sum_testLap]

/-- A single second derivative on the scalar flat test core. -/
theorem radial_test_hessian_norm_sq_le (f : Test) (i j : Axis) :
    ‖scalarL2 (testD i (testD j f))‖ ^ 2 ≤ ‖scalarL2 (testLap f)‖ ^ 2 := by
  rw [← radial_hessian_test_identity]
  exact (Finset.single_le_sum (f := fun k => ‖scalarL2 (testD i (testD k f))‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun l => ∑ k, ‖scalarL2 (testD l (testD k f))‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))

private theorem radial_vector_test_cross (U : Axis → Test) :
    let d := ∑ j, testD j (U j)
    (∑ i, ⟪scalarL2 (testLap (U i)), scalarL2 (testD i d)⟫_ℝ) =
      ∑ i, ‖scalarL2 (testD i d)‖ ^ 2 := by
  intro d
  calc
    _ = -(∑ i, ⟪scalarL2 (testLap (testD i (U i))), scalarL2 d⟫_ℝ) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have h := transfer_testD (testLap (U i)) d i
      have hc : testD i (testLap (U i)) = testLap (testD i (U i)) :=
        testLap_commutes [i] (U i)
      rw [hc] at h
      linarith only [h]
    _ = -⟪scalarL2 (testLap d), scalarL2 d⟫_ℝ := by
      simp only [← sum_inner, ← map_sum, d]
    _ = _ := by
      rw [← sum_testLap]
      rw [map_sum, sum_inner, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [transfer_testD (testD i d) d i, neg_neg, real_inner_self_eq_norm_sq]

private theorem radial_vector_test_lap_norm_sum_le (U : Axis → Test) :
    (∑ i, ‖scalarL2 (testLap (U i))‖ ^ 2) ≤ ∑ i, ‖scalarL2 (radialVectorLapTest U i)‖ ^ 2 := by
  let d := ∑ j, testD j (U j)
  have h (i : Axis) : ‖scalarL2 (radialVectorLapTest U i)‖ ^ 2 =
      ‖scalarL2 (testLap (U i))‖ ^ 2 +
        (2 / 3 : ℝ) * ⟪scalarL2 (testLap (U i)), scalarL2 (testD i d)⟫_ℝ +
        (1 / 9 : ℝ) * ‖scalarL2 (testD i d)‖ ^ 2 := by
    change ‖scalarL2 (testLap (U i) + (1 / 3 : ℝ) • testD i d)‖ ^ 2 = _
    simp only [map_add, map_smul, ← real_inner_self_eq_norm_sq,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm ((scalarL2 (testD i d))) (scalarL2 (testLap (U i)))]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [radial_vector_test_cross]
  have hnonneg : 0 ≤ ∑ i, ‖scalarL2 (testD i d)‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- A single second derivative on the vector flat test core, controlled
by the square sum of the full longitudinal source coordinates. -/
theorem radial_test_vector_hessian_norm_sq_le (U : Axis → Test) (i j k : Axis) :
    ‖scalarL2 (testD i (testD j (U k)))‖ ^ 2 ≤ ∑ l, ‖scalarL2 (radialVectorLapTest U l)‖ ^ 2 :=
  (radial_test_hessian_norm_sq_le (U k) i j).trans
    ((Finset.single_le_sum (f := fun l => ‖scalarL2 (testLap (U l))‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans
      (radial_vector_test_lap_norm_sum_le U))

end QG.Scalar.Geometry.Dirichlet
