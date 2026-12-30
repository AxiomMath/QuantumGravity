import QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningOrientation
import Mathlib.MeasureTheory.Integral.PeakFunction

/-! The central spin characters determine the value of a continuous function at the identity. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Binding.OccupiedCharacters

open private orientationCharacter orientationCharacter_cover orientation_cover_trace
  orientation_cover_trace_range from QG.Scalar.BlackHoles.Microscopic.Clocks.OpeningOrientation
open private quaternionMatrix quaternion_one quaternion_neg_one spinForm spinLength lengthSq
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingSpinCover

private abbrev character (j : ℕ) (g : VacancySO3) : ℂ := (MovingSpinCover.descended j g).trace

private def weight (g : VacancySO3) : ℝ := 3 + g.val.trace

private theorem character_eq (j : ℕ) (g : VacancySO3) :
    character j g = (orientationCharacter j g.val.trace : ℂ) := by
  obtain ⟨u, rfl⟩ := MovingSpinCover.cover_surjective g
  simpa only [character, MovingSpinCover.descended_cover] using (orientationCharacter_cover u j).symm

private theorem character_zero (g : VacancySO3) : character 0 g = 1 := by
  simp only [character_eq, orientationCharacter, Complex.ofReal_one]

private theorem weight_mul_zero (g : VacancySO3) :
    (weight g : ℂ) * character 0 g = 3 * character 0 g + character 1 g := by
  simp only [character_eq, orientationCharacter, Complex.ofReal_one, mul_one, weight,
    Complex.ofReal_add, Complex.ofReal_ofNat]

private theorem weight_mul_succ (j : ℕ) (g : VacancySO3) :
    (weight g : ℂ) * character (j + 1) g =
      4 * character (j + 1) g + (character (j + 2) g + character j g) := by
  simp only [character_eq, weight, orientationCharacter, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
  ring

private theorem continuous_weight : Continuous weight :=
  continuous_const.add continuous_subtype_val.matrix_trace

private theorem weight_one : weight 1 = 6 := by
  change 3 + (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 6
  norm_num [Matrix.trace_one]

private theorem weight_nonneg (g : VacancySO3) : 0 ≤ weight g := by
  obtain ⟨u, rfl⟩ := MovingSpinCover.cover_surjective g
  have h := (orientation_cover_trace_range u).1
  unfold weight
  linarith

private theorem weight_lt_weight_one (g : VacancySO3) (hg : g ≠ 1) : weight g < weight 1 := by
  obtain ⟨u, rfl⟩ := MovingSpinCover.cover_surjective g
  rw [weight_one]
  by_contra! hlarge
  have hle := (orientation_cover_trace_range u).2
  have htrace : (MovingSpinCover.cover u).val.trace = 3 := by
    unfold weight at hlarge
    linarith
  rw [orientation_cover_trace] at htrace
  let a := (u.val 0 0).re
  let b := (u.val 0 0).im
  let c := (u.val 0 1).re
  let d := (u.val 0 1).im
  have hlen : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 := spinLength u
  have ha : a ^ 2 = 1 := by change 4 * a ^ 2 - 1 = 3 at htrace; linarith
  have hb : b = 0 := by
    have hz : b ^ 2 = 0 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hz
  have hc : c = 0 := by
    have hz : c ^ 2 = 0 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hz
  have hd : d = 0 := by
    have hz : d ^ 2 = 0 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hz
  apply hg
  apply (MovingSpinCover.cover_eq_one_iff u).mpr
  have hu : u.val = quaternionMatrix a b c d := spinForm u
  rw [hu, hb, hc, hd]
  rcases sq_eq_one_iff.mp ha with ha | ha
  · exact Or.inl (ha ▸ quaternion_one)
  · exact Or.inr (ha ▸ quaternion_neg_one)

private theorem power_moments (F : VacancySO3 → ℂ) (hF : Continuous F)
    (h : ∀ j, (∫ g, character j g * F g ∂vacancySO3Haar) = 0) (n : ℕ) :
    (∫ g, weight g ^ n • F g ∂vacancySO3Haar) = 0 := by
  let W (n j : ℕ) (g : VacancySO3) : ℂ := (weight g : ℂ)^n * character j g * F g
  have hW (n j : ℕ) : Integrable (W n j) vacancySO3Haar :=
    ((((Complex.continuous_ofReal.comp continuous_weight).pow n).mul
      (MovingSpinCover.continuous_descended j).matrix_trace).mul hF).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hm (n : ℕ) : ∀ j, (∫ g, W n j g ∂vacancySO3Haar) = 0 := by
    induction n with
    | zero =>
        intro j
        simpa only [W, pow_zero, one_mul] using h j
    | succ n ih =>
        intro j
        cases j with
        | zero =>
            have hp (g : VacancySO3) : W (n + 1) 0 g = 3 * W n 0 g + W n 1 g := by
              dsimp only [W]
              rw [pow_succ]
              linear_combination ((weight g : ℂ)^n * F g) * weight_mul_zero g
            simp_rw [hp]
            rw [integral_add ((hW n 0).const_mul _) (hW n 1), integral_const_mul,
              ih 0, ih 1, mul_zero, add_zero]
        | succ j =>
            have hp (g : VacancySO3) : W (n + 1) (j + 1) g =
                4 * W n (j + 1) g + (W n (j + 2) g + W n j g) := by
              dsimp only [W]
              rw [pow_succ]
              linear_combination ((weight g : ℂ)^n * F g) * weight_mul_succ j g
            simp_rw [hp]
            have hsum : Integrable (fun g => W n (j + 2) g + W n j g) vacancySO3Haar :=
              (hW n (j + 2)).add (hW n j)
            rw [integral_add ((hW n (j + 1)).const_mul _) hsum,
              integral_add (hW n (j + 2)) (hW n j), integral_const_mul]
            simp only [ih, mul_zero, add_zero]
  simpa only [W, character_zero, mul_one, Complex.real_smul, Complex.ofReal_pow] using hm n 0

/-- Haar orthogonality to all descended spin characters forces a continuous function to vanish
at the identity. -/
theorem eq_zero_at_one (F : VacancySO3 → ℂ) (hF : Continuous F)
    (h : ∀ j, (∫ g, (MovingSpinCover.descended j g).trace * F g ∂vacancySO3Haar) = 0) :
    F 1 = 0 := by
  have ht := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ := vacancySO3Haar) (x₀ := 1) (s := univ) (g := F) isCompact_univ
    continuous_weight.continuousOn (fun g _ hg => weight_lt_weight_one g hg)
    (fun g _ => weight_nonneg g) (by rw [weight_one]; norm_num) (by simp) hF.continuousOn
  simp only [setIntegral_univ, power_moments F hF h, smul_zero] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end QG.Scalar.Binding.OccupiedCharacters
