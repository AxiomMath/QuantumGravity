import QG.Scalar.Scattering.PhaseSpace.PairFibreLorentz
import QG.Scalar.Scattering.PhaseSpace.PairBoostScreen
import QG.Scalar.Scattering.Trees.Vertices.Projection
import QG.Scalar.Scattering.SoftLimits.Packets.SoftContrast

/-! Recovering the measured angle and tensor labels in the exact pair chart. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private theorem unitDirection_smul_angle (r : ℝ) (hr : 0 < r) (n : Angle) :
    unitDirection (r • n.val) = n.val := by
  have h : ‖n.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using n.property
  rw [unitDirection, norm_smul, Real.norm_of_nonneg hr.le, h, mul_one,
    smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

theorem angleOf_smul_angle (r : ℝ) (hr : 0 < r) (n : Angle) :
    angleOf (r • n.val) = n := by
  unfold angleOf
  have h := unitDirection_smul_angle r hr n
  have hm : unitDirection (r • n.val) ∈ Metric.sphere (0 : Space3) 1 := by
    rw [h]
    exact n.property
  rw [dite_eq_left hm]
  exact Subtype.ext h

/-- The narrowing packet uses precisely the angular variable in the boosted
rest-pair chart, for every timelike total. -/
theorem mixedTest_angle_boostedRestPair (P : Four) (hP : ‖P.2‖ < P.1) (n : Angle) :
    let k := boostedRestPair P n
    angleOf (rest (total k) (nullVec (k 0))).2 = n := by
  intro k
  rw [total_boostedRestPair P hP n]
  have he : nullVec (k 0) = boostTo P (nullVec (opposite (invariantMass P) n.val 0)) := by
    exact Prod.ext (boostTo_null_energy P hP (opposite (invariantMass P) n.val 0)).symm rfl
  rw [he, rest_boostTo P hP]
  exact angleOf_smul_angle _ (half_pos (invariantMass_pos_of_future P hP)) n

theorem sum_project_mul_screen (k : Space3) (u : Hel → ℂ)
    (hu : Screen k (Sum.elim u 0)) (i j : Axis) :
    ∑ a, (Project k a i : ℂ) * u (a, j) = u (i, j) := by
  have ht : ∑ a, (k a : ℂ) * u (a,j) = 0 := hu.2.2 j
  have he (a : Axis) : (Project k a i : ℂ) * u (a,j) =
      (kr a i : ℂ) * u (a,j) - ((k i / ‖k‖ ^ 2 : ℝ) : ℂ) * ((k a : ℂ) * u (a,j)) := by
    simp only [Project, Matrix.of_apply, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  simp_rw [he, Finset.sum_sub_distrib, ← Finset.mul_sum, ht, mul_zero, sub_zero]
  simp only [kr, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The canonical TT matrix readout fixes every already screened tensor. -/
theorem ttBasisCoeff_screen_identity (k : Space3) (u : Hel → ℂ)
    (hu : Screen k (Sum.elim u 0)) (i j : Axis) :
    ∑ a, ∑ b, (ttBasisCoeff k a b i j : ℂ) * u (a,b) = u (i,j) := by
  have hs (a b : Axis) : u (a,b) = u (b,a) := hu.1 a b
  have hj (a b : Axis) : (∑ l, (Project k l b : ℂ) * u (a,l)) = u (a,b) := by
    simpa only [hs a] using sum_project_mul_screen k u hu b a
  have hp (i j : Axis) : ∑ a, ∑ b, (Project k a i : ℂ) * (Project k b j : ℂ) * u (a,b) = u (i,j) := by
    simp_rw [mul_assoc, ← Finset.mul_sum, hj]
    exact sum_project_mul_screen k u hu i j
  have htrace : ∑ a, ∑ b, (Project k a b : ℂ) * u (a,b) = 0 := by
    have ht (a : Axis) : (∑ b, (Project k a b : ℂ) * u (a,b)) = u (a,a) := by
      simp_rw [project_symm k a, hs a]
      exact sum_project_mul_screen k u hu a a
    simp_rw [ht]
    exact hu.2.1
  have hterm (a b : Axis) : (ttBasisCoeff k a b i j : ℂ) * u (a,b) =
      ((Project k a i : ℂ) * (Project k b j : ℂ) * u (a,b) +
       (Project k a j : ℂ) * (Project k b i : ℂ) * u (a,b) -
       (Project k i j : ℂ) * ((Project k a b : ℂ) * u (a,b))) / 2 := by
    simp only [ttBasisCoeff, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp, htrace, mul_zero, sub_zero, hs j i]
  ring

end QG.Scalar.Scattering
