import QG.Geometry.Hamiltonian.TensorL2

/-! An L² TT tensor is determined by its pairings with the prescribed TT tests. The
differential transverse block recovers each component tested against a bi-Laplacian, and
these scalar tests are dense. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace QG.Geometry
open ScalarModel

variable {u v : TensorL2}

private theorem WeakTT.column (h : WeakTT u) (j k : Axis) (g : Test) :
    (∑ i, ⟪u (i,j), scalarL2 (transverseTest i k g)⟫_ℝ) =
      ⟪u (k,j), scalarL2 (testLap g)⟫_ℝ := by
  simp only [transverseTest, map_sub, map_smul, inner_sub_right, real_inner_smul_right,
    Finset.sum_sub_distrib, h.div, sub_zero]
  simp [kr]

private theorem lap_transverse (i j : Axis) (g : Test) :
    testLap (transverseTest i j g) = transverseTest i j (testLap g) := by
  have he : testD i (testD j (testLap g)) = testLap (testD i (testD j g)) :=
    testLap_commutes [i,j] g
  simp only [transverseTest, map_sub, map_smul, he]

private theorem WeakTT.double (h : WeakTT u) (k l : Axis) (g : Test) :
    (∑ i, ∑ j, ⟪u (i,j), scalarL2 (transverseTest i k (transverseTest j l g))⟫_ℝ) =
      ⟪u (l,k), scalarL2 (testLap (testLap g))⟫_ℝ := by
  rw [Finset.sum_comm]
  simp_rw [h.column, lap_transverse, h.symm k]
  exact h.column k l (testLap g)

theorem WeakTT.block (h : WeakTT u) (k l : Axis) (g : Test) :
    ⟪u, tensorL2 (transverseBlock k l g).val⟫_ℝ =
      ⟪u (k,l), scalarL2 (testLap (testLap g))⟫_ℝ := by
  have ht : (∑ i, ∑ j, ⟪u (i,j),
      scalarL2 (transverseTest i j (transverseTest k l g))⟫_ℝ) = 0 := by
    rw [Finset.sum_comm]
    simp only [h.column, ← sum_inner, h.trace, inner_zero_left]
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [tensorL2_apply, transverseBlock_apply, map_smul, map_sub, map_add,
    real_inner_smul_right, inner_sub_right, inner_add_right, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, ht, h.double, h.symm l k]
  ring

theorem WeakTT.eq_zero (h : WeakTT u) (he : ∀ q : TT, ⟪u, tensorL2 q.val⟫_ℝ = 0) : u = 0 := by
  ext ⟨k,l⟩ : 1
  change u (k,l) = 0
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  refine dense_bilap_L2.induction_on (p := fun g => ⟪u (k,l), g⟫_ℝ = 0) (u (k,l))
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun g => ?_
  exact (h.block k l g).symm.trans (he _)

theorem WeakTT.ext (hu : WeakTT u) (hv : WeakTT v)
    (he : ∀ q : TT, ⟪u, tensorL2 q.val⟫_ℝ = ⟪v, tensorL2 q.val⟫_ℝ) : u = v := by
  have h : WeakTT (u - v) := spatialTT.sub_mem hu hv
  exact sub_eq_zero.mp (h.eq_zero fun q => by rw [inner_sub_left, he, sub_self])

theorem projectTT_iff :
    spatialTT.starProjection u = v ↔
      WeakTT v ∧ ∀ q : TT, ⟪v, tensorL2 q.val⟫_ℝ = ⟪u, tensorL2 q.val⟫_ℝ := by
  have h : WeakTT (spatialTT.starProjection u) := spatialTT.starProjection_apply_mem u
  have hp (q : TT) : ⟪spatialTT.starProjection u, tensorL2 q.val⟫_ℝ =
      ⟪u, tensorL2 q.val⟫_ℝ := by
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (tensorL2_mem q)]
  exact ⟨by rintro rfl; exact ⟨h, hp⟩, fun ⟨hv, he⟩ => h.ext hv fun q => (hp q).trans (he q).symm⟩

end QG.Geometry
