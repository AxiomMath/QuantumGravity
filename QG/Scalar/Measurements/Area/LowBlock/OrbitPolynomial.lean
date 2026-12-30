import QG.Scalar.Measurements.Area.LowBlock.CartesianExpansion
import QG.Scalar.Measurements.Area.LowBlock.HarmonicLift
import QG.Scalar.Measurements.Area.LowBlock.Substitute

/-! Rotate the scalar free variable along with the tensor momentum. All
remaining angular dependence in a marked entry is polynomial in nine
matrix coefficients, independently of the tested tensor mode. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Area.LowBlock

open ScalarModel ScalarModel.BH ScalarModel.Null Barriers QG.Scalar.Laboratory MvPolynomial

set_option maxHeartbeats 1000000

abbrev RotationIndex (d M : ℕ) := Axis × Axis → Fin (2+3*d+(M+3)+1)
abbrev RotationValues (d M : ℕ) := RotationIndex d M → ℝ

def rotationValues (d M : ℕ) (J : Space3 ≃ₗᵢ[ℝ] Space3) : RotationValues d M :=
  fun u => ∏ i : Axis × Axis, J (axis i.2) i.1 ^ (u i : ℕ)

private def rotated (x : Space3) (i : Axis) : MvPolynomial (Axis × Axis) ℝ :=
  ∑ j, C (x j) * X (i,j)

private theorem rotated_degree (x : Space3) (i : Axis) : (rotated x i).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])

private theorem rotated_eval (J : Space3 ≃ₗᵢ[ℝ] Space3) (x : Space3) (i : Axis) :
    eval (fun a : Axis × Axis => J (axis a.2) a.1) (rotated x i) = J x i := by
  have h : (∑ r : Axis, x r • axis r) = x := by
    simpa [axis] using (EuclideanSpace.basisFun Axis ℝ).sum_repr x
  simpa [rotated,map_sum,map_smul] using congrArg (fun v : Space3 => J v i) h

private theorem rotation_component {M : ℕ} {l : ModeIndex} (hl : l.degree ≤ M) (y : Space3) :
    ∃ P : MvPolynomial (Axis × Axis) ℝ, P.totalDegree ≤ M+3 ∧
      ∀ J : Space3 ≃ₗᵢ[ℝ] Space3,
        eval (fun a : Axis × Axis => J (axis a.2) a.1) P =
          angularFiber modes l (‖J y‖⁻¹ • J y) sc := by
  by_cases hy : y = 0
  · refine ⟨C (angularFiber modes l 0 sc),by simp,fun J => ?_⟩
    simp [hy]
  obtain ⟨P,hP,h⟩ := exists_harmonicLift l sc
  have hdeg : harmonicLiftDegree l ≤ M+3 := by
    unfold harmonicLiftDegree
    split <;> omega
  let w := ‖y‖⁻¹ • y
  have hw : ‖w‖ = 1 := by
    simp [w,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  refine ⟨bind₁ (rotated w) P,(totalDegree_substitute P _ (rotated_degree w)).trans
    (by rw [mul_one]; exact hP.trans hdeg),fun J => ?_⟩
  have hJ : ‖J w‖ = 1 := by rw [J.norm_map,hw]
  have hn : J w ≠ 0 := norm_ne_zero_iff.mp (by rw [hJ]; norm_num)
  simp only [eval_substitute,rotated_eval,h _ hn,hJ,one_pow,one_mul,inv_one,one_smul]
  simp only [w,J.norm_map,map_smul]

theorem exists_rotation_form {d M : ℕ} {l : ModeIndex} (hl : l.degree ≤ M)
    (a : CartIndex d) (i j : Axis) (x u y : Space3) (z : ℂ) :
    ∃ A : RotationValues d M →ₗ[ℝ] ℂ, ∀ J : Space3 ≃ₗᵢ[ℝ] Space3,
      z * ((J x i * J x j * cartMonomial a (J u) *
        angularFiber modes l (‖J y‖⁻¹ • J y) sc : ℝ) : ℂ) =
        A (rotationValues d M J) := by
  obtain ⟨P,hP,h⟩ := rotation_component hl y
  let F := rotated x i * rotated x j * cartPower a (rotated u) * P
  have hF : F.totalDegree ≤ 2+3*d+(M+3) := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ hP)
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (cartPower_degree a _ (rotated_degree u)))
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (rotated_degree x i) (rotated_degree x j))
  obtain ⟨c,hc⟩ := exists_rectangular_expansion hF
  refine ⟨Fintype.linearCombination ℝ (fun b => z*(c b : ℂ)),fun J => ?_⟩
  have he := hc (fun a : Axis × Axis => J (axis a.2) a.1)
  simp only [F,cartPower,map_mul,map_prod,map_pow,rotated_eval,h J] at he
  rw [show J x i * J x j * cartMonomial a (J u) * angularFiber modes l (‖J y‖⁻¹ • J y) sc = _
      from he.symm, Fintype.linearCombination_apply, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Complex.real_smul,Complex.ofReal_mul]
  unfold rotationValues
  ring

end QG.Scalar.Measurements.Area.LowBlock
