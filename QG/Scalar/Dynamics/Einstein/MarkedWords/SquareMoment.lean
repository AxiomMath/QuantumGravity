import QG.Scalar.Dynamics.Einstein.MarkedWords.ClippedSquare
import QG.Scalar.Dynamics.Einstein.MarkedWords.PropagatedCaps

/-! Clipped square bounds on propagated shells and the resulting removal moment. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Boson

namespace QG.Scalar.Fields

open private freeTotal_eq_mass_mul mass_pos from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false

/-- Both propagated shell tests bound the square of the physical one-leg
energy summed over the momenta below the shear edge. -/
theorem response_clipped_square_shell {c : Constants} {C : ℝ} (hC : 1 ≤ C) :
    ∃ B ≥ (1 : ℝ), ∀ {n : ℕ} {A : ℝ} {k : Shell n}, ResponsePropagationShell c C A k →
      ∃ d ≥ (1 : ℝ), d^(3/5 : ℝ) ≤ B*A ∧ Body.energy c k ≤ B*d ∧
        (clippedSquare c.hbar).value n k ≤ B*d^(17/20 : ℝ) := by
  classical
  let linearCoeff := 2*c.hbar*c.mass
  let bandCoeff := (c.mass^2 + linearCoeff)*C
  let hardCoeff := 6*(2*c.hbar)^2 + linearCoeff*C
  let B := max C (max bandCoeff hardCoeff)
  have hCB : C ≤ B := le_max_left _ _
  have hBandB : bandCoeff ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hHardB : hardCoeff ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hLinear₀ : 0 ≤ linearCoeff := by dsimp only [linearCoeff]; positivity [c.quantum, mass_pos (c := c)]
  have hMassFrequency (q : Space3) : c.mass * frequency c q = c.hbar * ‖q‖ := by
    simpa only [Body.energy, freeTotal_time, Fin.sum_univ_one] using
      (freeTotal_eq_mass_mul (c := c) (n := 1) (fun _ => q)).symm
  have hLinear (q : Space3) : clippedSquareLeg c.hbar q ≤ linearCoeff * frequency c q := by
    rw [show linearCoeff * frequency c q = (2*c.hbar) * (c.hbar*‖q‖) by
      dsimp only [linearCoeff]; rw [mul_assoc, hMassFrequency]]
    unfold clippedSquareLeg
    split
    · rename_i hq
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hq c.quantum.le).trans_eq (mul_comm ..))
        (mul_nonneg c.quantum.le (norm_nonneg _))
    · positivity [c.quantum]
  have hSquare (q : Space3) : clippedSquareLeg c.hbar q ≤ c.mass^2 * (frequency c q)^2 := by
    rw [← mul_pow, hMassFrequency]
    unfold clippedSquareLeg
    split <;> first | exact le_rfl | exact sq_nonneg _
  have hLeg (q : Space3) : clippedSquareLeg c.hbar q ≤ (2*c.hbar)^2 := by
    unfold clippedSquareLeg
    split
    · rename_i hq
      exact pow_le_pow_left₀ (mul_nonneg c.quantum.le (norm_nonneg _))
        (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hq c.quantum.le) 2
    · exact sq_nonneg _
  refine ⟨B, hC.trans hCB, fun {n A k} hk => ?_⟩
  obtain ⟨d, hd, hPrice, hEnergy, hCase⟩ := hk
  have hd₀ := zero_le_one.trans hd
  have hA₀ : 0 ≤ A := nonneg_of_mul_nonneg_right ((Real.rpow_nonneg hd₀ _).trans hPrice)
    (zero_lt_one.trans_le hC)
  have hDpow : 0 ≤ d^(17/20 : ℝ) := Real.rpow_nonneg hd₀ _
  refine ⟨d, hd, hPrice.trans (mul_le_mul_of_nonneg_right hCB hA₀),
    hEnergy.trans (mul_le_mul_of_nonneg_right hCB hd₀), ?_⟩
  change (∑ i, clippedSquareLeg c.hbar (k i)) ≤ _
  rcases hCase with ⟨I, hOutside, hMain⟩ | ⟨I, hCount, hRest⟩
  · have hOutside' : (responseBandSums c I k).1 ≤ C*d^(17/20 : ℝ) :=
      hOutside.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hd (by norm_num)) (zero_le_one.trans hC))
    calc
      _ ≤ ∑ i, if frequency c (k i) ∈ I then c.mass^2 * (frequency c (k i))^2
          else linearCoeff * frequency c (k i) := by
        apply Finset.sum_le_sum
        intro i _
        split
        · exact hSquare _
        · exact hLinear _
      _ = c.mass^2 * (responseBandSums c I k).2 + linearCoeff * (responseBandSums c I k).1 := by
        simp only [responseBandSums, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : frequency c (k i) ∈ I <;> simp [hi]
      _ ≤ c.mass^2 * (C*d^(17/20 : ℝ)) + linearCoeff * (C*d^(17/20 : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hMain (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hOutside' hLinear₀)
      _ = bandCoeff * d^(17/20 : ℝ) := by dsimp only [bandCoeff]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hBandB hDpow
  · have hRestEnergy : (∑ i ∈ Iᶜ, frequency c (k i)) ≤ C*d^(2/5 : ℝ) := by
      change (∑ i, frequency c (k i)) - (∑ i ∈ I, frequency c (k i)) ≤ _ at hRest
      rw [← I.sum_add_sum_compl (fun i => frequency c (k i)), add_sub_cancel_left] at hRest
      exact hRest
    have hHard : (∑ i ∈ I, clippedSquareLeg c.hbar (k i)) ≤ 6*(2*c.hbar)^2 := calc
      _ ≤ ∑ _i ∈ I, (2*c.hbar)^2 := Finset.sum_le_sum fun i _ => hLeg (k i)
      _ = (I.card : ℝ)*(2*c.hbar)^2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hCount) (sq_nonneg _)
    have hTail : (∑ i ∈ Iᶜ, clippedSquareLeg c.hbar (k i)) ≤ linearCoeff*(C*d^(17/20 : ℝ)) := calc
      _ ≤ ∑ i ∈ Iᶜ, linearCoeff * frequency c (k i) := Finset.sum_le_sum fun i _ => hLinear (k i)
      _ = linearCoeff * (∑ i ∈ Iᶜ, frequency c (k i)) := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hRestEnergy.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hd (by norm_num)) (zero_le_one.trans hC))) hLinear₀
    rw [← I.sum_add_sum_compl (fun i => clippedSquareLeg c.hbar (k i))]
    calc
      _ ≤ 6*(2*c.hbar)^2 + linearCoeff*(C*d^(17/20 : ℝ)) := add_le_add hHard hTail
      _ ≤ (6*(2*c.hbar)^2)*d^(17/20 : ℝ) + linearCoeff*(C*d^(17/20 : ℝ)) :=
        add_le_add (le_mul_of_one_le_right (show 0 ≤ 6*(2*c.hbar)^2 by positivity)
          (Real.one_le_rpow hd (by norm_num : (0 : ℝ) ≤ 17/20))) le_rfl
      _ = hardCoeff*d^(17/20 : ℝ) := by dsimp only [hardCoeff]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hHardB hDpow

/-- Interpolation on the momenta below the shear edge recovers the original
`23/15` price from the energy and clipped square bounds. -/
theorem response_clipped_moment {c : Constants} {C : ℝ} (hC : 1 ≤ C) :
    ∃ B ≥ (1 : ℝ), ∀ {n : ℕ} {A : ℝ} {k : Shell n} {d : ℝ},
      1 ≤ d → d^(3/5 : ℝ) ≤ C*A → Body.energy c k ≤ C*d →
      (clippedSquare c.hbar).value n k ≤ C*d^(17/20 : ℝ) →
        responseMomentObservable.value n k ≤ B*A^(23/15 : ℝ) := by
  classical
  let E := c.mass*C/c.hbar
  let Q := C/c.hbar^2
  let coeff := E^(7/15 : ℝ) * Q^(8/15 : ℝ) * C^(23/15 : ℝ)
  have hMass : 0 < c.mass := mass_pos
  have hC₀ := zero_le_one.trans hC
  have hE : 0 ≤ E := div_nonneg (mul_nonneg hMass.le hC₀) c.quantum.le
  have hQ : 0 ≤ Q := div_nonneg hC₀ (sq_nonneg _)
  refine ⟨max 1 coeff, le_max_left _ _, fun {n A k d} hd hPrice hEnergy hSquare => ?_⟩
  have hA₀ : 0 ≤ A := nonneg_of_mul_nonneg_right
    ((Real.rpow_nonneg (zero_le_one.trans hd) _).trans hPrice) (zero_lt_one.trans_le hC)
  let s := Finset.univ.filter (fun i : Fin n => ‖k i‖ ≤ 2)
  have hFirst : (∑ i ∈ s, ‖k i‖) ≤ E*d := calc
    _ ≤ (c.mass*(C*d))/c.hbar := by
      apply (le_div_iff₀ c.quantum).2
      calc
        _ ≤ (∑ i, ‖k i‖)*c.hbar := mul_le_mul_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => norm_nonneg (k i)))
          c.quantum.le
        _ = c.mass * Body.energy c k := by
          rw [← freeTotal_eq_mass_mul, freeTotal_time, mul_comm, Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hEnergy hMass.le
    _ = _ := by dsimp only [E]; ring
  have hReadSquare : (∑ i ∈ s, ‖k i‖ ^ (2 : ℝ))*c.hbar^2 = (clippedSquare c.hbar).value n k := by
    simp only [Finset.sum_mul, Real.rpow_two]
    change (∑ i ∈ s, ‖k i‖^2*c.hbar^2) = ∑ i, clippedSquareLeg c.hbar (k i)
    simp only [s, Finset.sum_filter, clippedSquareLeg]
    apply Finset.sum_congr rfl
    intro i _
    split <;> ring
  have hSecond : (∑ i ∈ s, ‖k i‖ ^ (2 : ℝ)) ≤ Q*d^(17/20 : ℝ) := calc
    _ ≤ (C*d^(17/20 : ℝ))/c.hbar^2 := (le_div_iff₀ (pow_pos c.quantum _)).2 (hReadSquare.trans_le hSquare)
    _ = _ := by dsimp only [Q]; ring
  have hMoment := response_placement_twoRemoval_moment s (∅ : Finset (Fin n)) (fun i => ‖k i‖)
    (B₃ := 0) (edge := 0) hd hA₀ hC₀ hE hQ le_rfl le_rfl hPrice
    (fun _ _ => norm_nonneg _) (by simp) hFirst hSecond (by simp)
  have hReadMoment : responseMomentObservable.value n k = ∑ i ∈ s, ‖k i‖^(23/15 : ℝ) := by
    simp only [responseMomentObservable, responseRemovalLeg, s, Finset.sum_filter]
  rw [hReadMoment]
  have hBound : (∑ i ∈ s, ‖k i‖^(23/15 : ℝ)) ≤ coeff * A^(23/15 : ℝ) := by
    simpa only [Finset.sum_empty, add_zero, mul_zero, coeff] using hMoment
  exact hBound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hA₀ _))

end QG.Scalar.Fields
