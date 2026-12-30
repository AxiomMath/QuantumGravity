import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationCoherentEstimate

/-! Anti-normal monomials in the exact joint coherent coordinates. -/

noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open private gaussianMonomial gaussianProduct gaussianMass from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationGaussianMoments
open private calibrationFactorialRoot calibration_coherent_entry from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOccupationMoments

section OneAnnulus
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def calibrationMonomial (p q : ι → ℕ) (z : ι → ℂ) : ℂ :=
  ∏ i, z i ^ p i * conj (z i) ^ q i

private theorem calibration_coherent_monomial (a b p q : ι → ℕ) :
    let F (z : ι → ℂ) := calibrationMonomial p q z *
      (conj (responseCalibrationCoherentCoeff a z) * responseCalibrationCoherentCoeff b z)
    Integrable F ∧ (∫ z, F z) =
      if a + q = b + p then gaussianMass (a + q) /
        (calibrationFactorialRoot a * calibrationFactorialRoot b) else 0 := by
  intro F
  have hF : F = fun z => gaussianProduct (a + q) (b + p) 0 z /
      (calibrationFactorialRoot a * calibrationFactorialRoot b) := by
    funext z
    have h := calibration_coherent_entry a b 0 z
    simp only [pow_zero, Complex.ofReal_one, one_mul] at h
    change calibrationMonomial p q z *
      (conj (responseCalibrationCoherentCoeff a z) * responseCalibrationCoherentCoeff b z) = _
    rw [h, ← mul_div_assoc]
    congr 1
    simp only [calibrationMonomial, gaussianProduct, pow_zero, one_mul]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simp only [gaussianMonomial, Pi.add_apply, pow_add]
    ring
  rw [hF]
  refine ⟨(responseCalibration_gaussianProduct (a + q) (b + p) 0).1.div_const _, ?_⟩
  rw [integral_div, (responseCalibration_gaussianProduct (a + q) (b + p) 0).2]
  by_cases hab : a + q = b + p <;> simp [hab]
end OneAnnulus

section Joint
variable {J : Type*} [Fintype J] (I : J → Type*)
  [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

/-- The product of divided annihilation and creation symbols. The
multiplicities count repeated coordinates even on the same annulus. -/
def responseCalibrationDividedMonomial (p q : ∀ j, I j → ℕ) (r : ℝ) (z : ∀ j, I j → ℂ) : ℂ :=
  ((r : ℂ)⁻¹ ^ (∑ j, ∑ i, (p j i + q j i))) * ∏ j, calibrationMonomial (p j) (q j) (z j)

/-- The dimension-free normalized entry is the factorial ratio of
first raising the input by `q` and then lowering it by `p`. -/
def responseCalibrationDividedEntry (a b p q : ∀ j, I j → ℕ) (r : ℝ) : ℂ :=
  ((r : ℂ)⁻¹ ^ (∑ j, ∑ i, (p j i + q j i))) *
    if a + q = b + p then
      ∏ j, (∏ i, (((a j i + q j i).factorial : ℕ) : ℂ)) /
        (calibrationFactorialRoot (a j) * calibrationFactorialRoot (b j))
    else 0

/-- The joint divided monomial gives the exact anti-normal coherent
matrix, with the spectral selection rule at every coordinate. -/
theorem responseCalibration_joint_divided_entry (a b p q : ∀ j, I j → ℕ) (r : ℝ) :
    let F (z : ∀ j, I j → ℂ) := responseCalibrationDividedMonomial I p q r z *
      (conj (∏ j, responseCalibrationCoherentCoeff (a j) (z j)) *
        ∏ j, responseCalibrationCoherentCoeff (b j) (z j))
    Integrable F ∧ (∫ z, F z) =
      (∏ j, (Real.pi : ℂ) ^ Fintype.card (I j)) * responseCalibrationDividedEntry I a b p q r := by
  classical
  intro F
  let entry (j : J) (z : I j → ℂ) := calibrationMonomial (p j) (q j) z *
    (conj (responseCalibrationCoherentCoeff (a j) z) * responseCalibrationCoherentCoeff (b j) z)
  let c := (r : ℂ)⁻¹ ^ (∑ j, ∑ i, (p j i + q j i))
  have he : F = fun z => c * ∏ j, entry j (z j) := by
    funext z
    dsimp only [F, responseCalibrationDividedMonomial, c, entry]
    rw [map_prod, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hM (j : J) := calibration_coherent_monomial (a j) (b j) (p j) (q j)
  rw [he]
  refine ⟨(Integrable.fintype_prod_dep (f := entry) (fun j => (hM j).1)).const_mul c, ?_⟩
  rw [integral_const_mul, integral_fintype_prod_volume_eq_prod entry]
  have hm (j : J) : (∫ z, entry j z) = _ := (hM j).2
  simp_rw [hm]
  change c * _ = _ * (c * _)
  by_cases hab : a + q = b + p
  · have hinner (j : J) : a j + q j = b j + p j := congrFun hab j
    simp only [ite_eq_left hab, hinner, ite_true, gaussianMass, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Pi.add_apply, mul_div_assoc]
    rw [mul_left_comm]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hab
    rw [ite_eq_right hab, mul_zero, mul_zero, Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), mul_zero]


/-- The coherent divided-monomial integral on finite joint columns is
its exact occupation matrix, tensored with the identity of the common
spectator. Input and output sets remain separate, so either original
count cut can be used. -/
theorem responseCalibration_joint_divided_matrix
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (R T : Finset (∀ j, I j → ℕ)) (u v : (∀ j, I j → ℕ) → E)
    (p q : ∀ j, I j → ℕ) (r : ℝ) :
    let F (z : ∀ j, I j → ℂ) := responseCalibrationDividedMonomial I p q r z *
      ⟪responseCalibrationJointAnalysis I T v z, responseCalibrationJointAnalysis I R u z⟫_ℂ
    Integrable F ∧ (∫ z, F z) =
      (∏ j, (Real.pi : ℂ) ^ Fintype.card (I j)) *
        ∑ b ∈ T, ∑ a ∈ R, responseCalibrationDividedEntry I a b p q r * ⟪v b, u a⟫_ℂ := by
  intro F
  let M (a b : ∀ j, I j → ℕ) (z : ∀ j, I j → ℂ) := responseCalibrationDividedMonomial I p q r z *
    (conj (∏ j, responseCalibrationCoherentCoeff (a j) (z j)) *
      ∏ j, responseCalibrationCoherentCoeff (b j) (z j))
  have hM (a b : ∀ j, I j → ℕ) := responseCalibration_joint_divided_entry I a b p q r
  have hF : F = fun z => ∑ b ∈ T, ∑ a ∈ R, M a b z * ⟪v b, u a⟫_ℂ := by
    funext z
    dsimp only [F, responseCalibrationJointAnalysis]
    rw [sum_inner]
    simp_rw [inner_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    rw [inner_smul_left, inner_smul_right, starRingEnd_self_apply]
    dsimp only [M]
    ring
  rw [hF]
  refine ⟨integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ => (hM a b).1.mul_const _, ?_⟩
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun a _ => (hM a b).1.mul_const _),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [integral_finsetSum _ (fun a _ => (hM a b).1.mul_const _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_mul_const, (hM a b).2, mul_assoc]

end Joint
end QG.Scalar.Fields
