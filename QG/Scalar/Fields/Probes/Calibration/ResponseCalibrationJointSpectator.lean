import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationJointMoments
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationSpectatorMoments

/-! The squared symbol weight on joint selected occupations, with one
common spectator vector for each occupation word. -/

noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

section JointSpectator
variable {J : Type*} [Fintype J] (I : J → Type*)
  [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Coherent analysis in several annuli, allowing arbitrary entanglement
among their selected occupations and with the common spectator. -/
def responseCalibrationJointAnalysis (R : Finset (∀ j, I j → ℕ))
    (u : (∀ j, I j → ℕ) → E) (z : ∀ j, I j → ℂ) : E :=
  ∑ a ∈ R, (conj (∏ j, responseCalibrationCoherentCoeff (a j) (z j))) • u a

/-- Joint radial moments on a finite occupation superposition. The
full spectator inner product is retained before the Gaussian integral. -/
theorem responseCalibration_joint_spectator_moment
    (R : Finset (∀ j, I j → ℕ)) (u : (∀ j, I j → ℕ) → E) (l : J → ℕ) :
    let W (z : ∀ j, I j → ℂ) := (∏ j, responseCalibrationRadiusSq (z j) ^ l j) *
      ‖responseCalibrationJointAnalysis I R u z‖ ^ 2
    Integrable W ∧
      (∫ z, W z) = (∏ j, Real.pi ^ Fintype.card (I j)) *
        ∑ a ∈ R, (∏ j, (((∑ i, a j i) + Fintype.card (I j)).ascFactorial (l j) : ℝ)) *
          ‖u a‖ ^ 2 := by
  classical
  intro W
  let M (a b : ∀ j, I j → ℕ) := responseCalibrationJointEntry I b a l
  have hEq : (fun z => (W z : ℂ)) =
      fun z => ∑ a ∈ R, ∑ b ∈ R, M a b z * ⟪u a, u b⟫_ℂ := by
    funext z
    dsimp only [W]
    rw [Complex.ofReal_mul, Complex.ofReal_pow ‖responseCalibrationJointAnalysis I R u z‖ 2,
      ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K]
    simp only [responseCalibrationJointAnalysis]
    rw [sum_inner]
    simp_rw [inner_sum, Finset.mul_sum, M]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [inner_smul_left, inner_smul_right, starRingEnd_self_apply]
    simp only [responseCalibrationJointEntry, Finset.prod_mul_distrib, map_prod,
      RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    ring
  have hM (a b : ∀ j, I j → ℕ) : Integrable (M a b) :=
    (responseCalibration_joint_coherent_moment I b a l).1
  have hInt : Integrable (fun z => (W z : ℂ)) := by
    rw [hEq]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (hM a b).mul_const _
  refine ⟨by simpa only [RCLike.re_to_complex, Complex.ofReal_re] using hInt.re, ?_⟩
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, hEq, integral_finsetSum _ (fun a _ =>
    integrable_finsetSum _ fun b _ => (hM a b).mul_const _)]
  rw [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [integral_finsetSum _ (fun b _ => (hM a b).mul_const _), Complex.ofReal_mul]
  dsimp only [M]
  simp_rw [integral_mul_const, (responseCalibration_joint_coherent_moment I _ _ l).2, ite_mul,
    zero_mul, Finset.sum_ite_eq', ha, ite_true, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow, Complex.ofReal_prod,
    Complex.ofReal_natCast, Finset.prod_mul_distrib]
  ring

/-- Here $l_j$ counts the assigned five-leg slots in annulus $j$.
The bound is valid on either selected occupation superposition and
keeps the ladder factors $\sqrt{s_j}/r$ separate by annulus. -/
theorem responseCalibration_joint_spectator_divided
    (R : Finset (∀ j, I j → ℕ)) (u : (∀ j, I j → ℕ) → E) (l n : J → ℕ)
    (hn : ∀ a ∈ R, ∀ j, ∑ i, a j i ≤ n j)
    (s : J → ℝ) (hs : ∀ j, 0 ≤ s j) (r : ℝ) :
    let W (z : ∀ j, I j → ℂ) := (∏ j, ((s j / r^2) * responseCalibrationRadiusSq (z j)) ^ l j) *
      ‖responseCalibrationJointAnalysis I R u z‖ ^ 2
    Integrable W ∧
      (∫ z, W z) ≤ (∏ j, Real.pi ^ Fintype.card (I j)) *
        (∏ j, ((s j / r^2) * (n j + Fintype.card (I j) + l j : ℕ))^(l j)) *
        ∑ a ∈ R, ‖u a‖ ^ 2 := by
  intro W
  let B := ∏ j, (s j / r^2)^l j
  let πd := ∏ j, Real.pi ^ Fintype.card (I j)
  let K := ∏ j, ((s j / r^2) * (n j + Fintype.card (I j) + l j : ℕ))^(l j)
  have he : W = fun z => B *
      ((∏ j, responseCalibrationRadiusSq (z j)^l j) *
        ‖responseCalibrationJointAnalysis I R u z‖ ^ 2) := by
    funext z
    dsimp only [W, B]
    simp_rw [mul_pow, Finset.prod_mul_distrib, mul_assoc]
  have hi := responseCalibration_joint_spectator_moment I R u l
  rw [he, integral_const_mul, hi.2]
  refine ⟨hi.1.const_mul _, ?_⟩
  change B * (πd * _) ≤ πd * K * _
  rw [mul_left_comm B πd, mul_assoc πd K]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => pow_nonneg Real.pi_pos.le _)
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  simp only [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change B * _ ≤ K
  dsimp only [B, K]
  rw [← Finset.prod_mul_distrib]
  exact responseCalibration_joint_divided_price I a l n (hn a ha) s hs r

end JointSpectator

end QG.Scalar.Fields
