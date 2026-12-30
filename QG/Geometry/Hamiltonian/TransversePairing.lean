import QG.Geometry.Hamiltonian.ProjectedForce

/-! A differential test for a nonzero spatial TT projection.
Integration by parts moves both transverse factors to the input. -/

noncomputable section
open scoped InnerProductSpace
namespace QG.Geometry
open ScalarModel

theorem transverse_pair (f g : Test) (i j : Axis) :
    ⟪scalarL2 f, scalarL2 (transverseTest i j g)⟫_ℝ =
      ⟪scalarL2 (transverseTest i j f), scalarL2 g⟫_ℝ := by
  simp only [transverseTest, testLap, sum_apply, ContinuousLinearMap.comp_apply, map_sub,
    map_sum, map_smul, inner_sub_right, inner_sub_left, real_inner_smul_right,
    real_inner_smul_left, inner_sum, sum_inner, testL2_ibp, neg_neg]
  rw [testD_comm f j i]

/-- Twice the adjoint of the diagonal transverse block at k. -/
def blockRead (k : Axis) (S : TensorTest) : Test :=
  ∑ i, ∑ j, (transverseTest j k (transverseTest i k (S i j)) +
    transverseTest j k (transverseTest i k (S i j)) -
    transverseTest k k (transverseTest i j (S i j)))

theorem block_pair (k : Axis) (S : TensorTest) (g : Test) :
    ⟪tensorL2 S, tensorL2 (transverseBlock k k g).val⟫_ℝ =
      (2 : ℝ)⁻¹ * ⟪scalarL2 (blockRead k S), scalarL2 g⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [tensorL2_apply, transverseBlock_apply, blockRead, map_smul, map_add,
    map_sub, map_sum, inner_add_right, inner_sub_right, real_inner_smul_right, sum_inner,
    inner_add_left, inner_sub_left, transverse_pair, Finset.mul_sum]

theorem scalarForce_ne_of_block (c : Constants) (f : Test) (k : Axis)
    (h : blockRead k (gradientOuter f f) ≠ 0) : scalarForce c f ≠ 0 := by
  intro he
  let g := blockRead k (gradientOuter f f)
  have hp : ⟪scalarForce c f, tensorL2 (transverseBlock k k g).val⟫_ℝ = 0 := by
    rw [he, inner_zero_left]
  rw [scalarForce, real_inner_smul_left, (projectTT_iff.mp rfl).2, block_pair] at hp
  have hc : 0 < c.kappa / 2 := half_pos (kappa_pos c)
  have hg : ⟪scalarL2 g, scalarL2 g⟫_ℝ = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hc.ne')).resolve_left (by norm_num)
  exact h (Approximation.toL2_injective ((inner_self_eq_zero.mp hg).trans (map_zero scalarL2).symm))

end QG.Geometry
