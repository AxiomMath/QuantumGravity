import QG.Geometry.Hamiltonian.CubicAdjoint
import QG.Geometry.Hamiltonian.CurvaturePolynomial

/-! The symmetric Euler derivative of the integrated cubic curvature. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace QG.Geometry
open ScalarModel

theorem tensorL2_injective : Function.Injective tensorL2 := by
  intro p q h
  funext i j
  exact Approximation.toL2_injective (congrArg (fun z : TensorL2 => z (i,j)) h)

private def symmetrizeTest (q : TensorTest) : TensorTest :=
  (2:ℝ)⁻¹ • (q + fun i j => q j i)

private theorem symmetrizeTest_pair (q h : TensorTest) (hs : ∀ i j, h i j = h j i) :
    ⟪tensorL2 (symmetrizeTest q), tensorL2 h⟫_ℝ = ⟪tensorL2 q, tensorL2 h⟫_ℝ := by
  have ht : ⟪tensorL2 (fun i j => q j i), tensorL2 h⟫_ℝ = ⟪tensorL2 q, tensorL2 h⟫_ℝ := by
    simp only [PiLp.inner_apply, Fintype.sum_prod_type, tensorL2_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs i j]
  rw [symmetrizeTest, map_smul, map_add, real_inner_smul_left, inner_add_left, ht]
  ring

def IsCurvatureEuler (q A : TensorTest) : Prop :=
  (∀ i j, A i j = A j i) ∧ ∀ h : TensorTest, (∀ i j, h i j = h j i) →
    HasDerivAt (fun t : ℝ => ∫ x, curvaturePolynomial 3 (q + t • h) x)
      ⟪tensorL2 A, tensorL2 h⟫_ℝ 0

theorem curvature_euler (q : TensorTest) :
    Integrable (curvaturePolynomial 3 q) ∧ ∃! A : TensorTest, IsCurvatureEuler q A := by
  obtain ⟨hi, A, hA⟩ := (DifferentialPoly.curvature 3).euler rfl q
  have ha : IsCurvatureEuler q (symmetrizeTest A) := by
    constructor
    · intro i j
      simp only [symmetrizeTest, Pi.smul_apply, Pi.add_apply, add_comm (A i j)]
    · intro h hs
      rw [symmetrizeTest_pair A h hs]
      exact hA h
  refine ⟨hi, _, ha, fun B hB => ?_⟩
  let H := B - symmetrizeTest A
  have hs (i j : Axis) : H i j = H j i := by
    rw [show H i j = B i j - symmetrizeTest A i j by rfl, hB.1 i j, ha.1 i j]
    rfl
  have he := (hB.2 H hs).unique (ha.2 H hs)
  have hz : ⟪tensorL2 H, tensorL2 H⟫_ℝ = 0 := by
    rw [show tensorL2 H = tensorL2 B - tensorL2 (symmetrizeTest A) from map_sub tensorL2 _ _]
    rw [inner_sub_left]
    rw [map_sub] at he
    exact sub_eq_zero.mpr he
  apply sub_eq_zero.mp
  apply tensorL2_injective
  rw [map_zero]
  exact inner_self_eq_zero.mp hz

def curvatureEuler (q : TensorTest) : TensorTest := (curvature_euler q).2.choose

theorem curvatureEuler_spec (q : TensorTest) : IsCurvatureEuler q (curvatureEuler q) :=
  (curvature_euler q).2.choose_spec.1

theorem curvatureEuler_tt (q h : TT) :
    HasDerivAt (fun t : ℝ => ∫ x, curvCoeff 3 (q + t • h) x)
      ⟪tensorL2 (curvatureEuler q.val), tensorL2 h.val⟫_ℝ 0 := by
  simp_rw [← curvaturePolynomial_tt]
  exact (curvatureEuler_spec q.val).2 h.val (tt_spec h).1

end QG.Geometry
