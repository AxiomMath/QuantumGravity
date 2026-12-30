import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOccupationMoments

/-! Gaussian product moments for independently selected physical annuli. -/

noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace QG.Scalar.Fields

section Annuli
variable {J : Type*} [Fintype J] (I : J → Type*)
  [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]

/-- A radial power per annulus. When a scale occurs in multiple assigned
slots, its exponent counts those slots and there is one Gaussian
coordinate vector for the whole annulus. -/
def responseCalibrationJointEntry (a b : ∀ j, I j → ℕ) (l : J → ℕ)
    (z : ∀ j, I j → ℂ) : ℂ :=
  ∏ j, (responseCalibrationRadiusSq (z j) ^ l j : ℝ) *
    conj (responseCalibrationCoherentCoeff (a j) (z j)) *
    responseCalibrationCoherentCoeff (b j) (z j)

/-- The independent Gaussian moments multiply on the selected
occupation sectors. Each dimension correction stays on its own annulus. -/
theorem responseCalibration_joint_coherent_moment (a b : ∀ j, I j → ℕ) (l : J → ℕ) :
    Integrable (responseCalibrationJointEntry I a b l) ∧
      (∫ z, responseCalibrationJointEntry I a b l z) =
        if a = b then ∏ j, (Real.pi : ℂ) ^ Fintype.card (I j) *
          (((∑ i, a j i) + Fintype.card (I j)).ascFactorial (l j) : ℂ)
        else 0 := by
  classical
  let entry (j : J) (z : I j → ℂ) : ℂ := (responseCalibrationRadiusSq z ^ l j : ℝ) *
    conj (responseCalibrationCoherentCoeff (a j) z) * responseCalibrationCoherentCoeff (b j) z
  have hj (j : J) := responseCalibration_coherent_radial_moment (a j) (b j) (l j)
  constructor
  · change Integrable (fun z : (j : J) → I j → ℂ => ∏ j, entry j (z j))
    exact Integrable.fintype_prod_dep (f := entry) (fun j => (hj j).1)
  change (∫ z : (j : J) → I j → ℂ, ∏ j, entry j (z j)) = _
  rw [integral_fintype_prod_volume_eq_prod entry]
  have hM (j : J) : (∫ z, entry j z) = _ := (hj j).2
  simp_rw [hM]
  by_cases h : a = b
  · subst b
    simp
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

omit [∀ j, DecidableEq (I j)] in
/-- The radial weight for every assigned scale after inserting its
individual divisors. Its eigenvalue is bounded using the original
annular counts and the corresponding selected dimensions. -/
theorem responseCalibration_joint_divided_price (a : ∀ j, I j → ℕ)
    (l n : J → ℕ) (hn : ∀ j, ∑ i, a j i ≤ n j)
    (s : J → ℝ) (hs : ∀ j, 0 ≤ s j) (r : ℝ) :
    ∏ j, (s j / r^2)^(l j) * (((∑ i, a j i) + Fintype.card (I j)).ascFactorial (l j) : ℝ) ≤
      ∏ j, ((s j / r^2) * (n j + Fintype.card (I j) + l j : ℕ))^(l j) := by
  apply Finset.prod_le_prod₀
  · exact fun j _ => mul_nonneg (pow_nonneg (div_nonneg (hs j) (sq_nonneg _)) _) (Nat.cast_nonneg _)
  · intro j _
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (div_nonneg (hs j) (sq_nonneg _)) _)
    exact_mod_cast (Nat.ascFactorial_le (l j) (Nat.le_succ_of_le
      (Nat.add_le_add_right (hn j) _))).trans (Nat.ascFactorial_le_pow_add (n j + Fintype.card (I j)) (l j))

end Annuli

end QG.Scalar.Fields
