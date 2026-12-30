import QG.Scalar.Dynamics.Einstein.MarkedWords.RetainedSupport

/-! A lower ordinary-energy cutoff for each retained group at its original price. -/

noncomputable section

namespace QG.Scalar.Fields

open Filter MeasureTheory Set ScalarModel ScalarModel.BH Boson
open private energyProjection_of_shell freeTotal_eq_mass_mul mass_pos
  from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph

set_option autoImplicit false

/-- Both old and carrying rows keep the grouped input above a positive
multiple of the original dyadic price raised to `3/2`. -/
theorem response_retained_lower {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {C : ℝ} (hC : 1 ≤ C) :
    ∃ D > (0 : ℝ), ∀ (R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
      (A : ℝ) (order : ResponseRetainedRow ≃ ℕ) (v : x.H.E) (j : ℕ),
      let g := responseRetainedGroup S C R₀ patch A order v j
      x.F.energy.P (Ici (D * r j ^ (3/2 : ℝ))) g = g := by
  have hMass : 0 < c.mass := mass_pos
  have hCpos := zero_lt_one.trans_le hC
  have hC2 : 0 < C^2 := sq_pos_of_pos hCpos
  refine ⟨c.mass / C^2, div_pos hMass hC2, ?_⟩
  intro R₀ patch A order v j
  let a := r j
  have ha : 1 ≤ a := by unfold a r; exact one_le_pow₀ (by norm_num)
  have ha₀ := zero_le_one.trans ha
  apply energyProjection_of_shell x measurableSet_Ici
  intro n
  filter_upwards [response_retained_group_support S C R₀ patch A order v j n] with k hk σ hσ
  rw [hF] at hσ
  obtain ⟨i, l, hTest⟩ := hk σ hσ
  let d : ℝ := 2 ^ l
  have hd₀ : 0 ≤ d := by dsimp [d]; positivity
  have hLower : a ^ (3/2 : ℝ) ≤ C^2 * Body.energy c k := by
    unfold responseRetainedTest at hTest
    dsimp only at hTest
    by_cases hi : i = 2
    · rw [ite_eq_left hi] at hTest
      obtain ⟨_, _, _, hRel, _, hRest, _, _⟩ := hTest
      have hDyad := Real.rpow_le_rpow ha₀ hRel (by norm_num : (0 : ℝ) ≤ 3/2)
      rw [Real.mul_rpow hCpos.le (Real.rpow_nonneg hd₀ _), ← Real.rpow_mul hd₀,
        show (2/3 : ℝ)*(3/2) = 1 by norm_num, Real.rpow_one] at hDyad
      have hLength : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
      have hRestUpper : responseRestEnergy c a k σ ≤ Body.energy c k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun m _ _ => mul_nonneg hLength.le (norm_nonneg (k m)))
      have hCoeff : C ^ (3/2 : ℝ) ≤ C^2 := by
        rw [← Real.rpow_two]
        exact Real.rpow_le_rpow_of_exponent_le hC (by norm_num)
      exact hDyad.trans (mul_le_mul hCoeff (hRest.1.trans hRestUpper) hd₀ hC2.le)
    · rw [ite_eq_right hi] at hTest
      obtain ⟨_, _, hRel, hOrd, _, _⟩ := hTest
      have hDyad : d ≤ C * Body.energy c k := by
        simpa only [mul_comm] using (div_le_iff₀ hCpos).mp hOrd.1
      calc
        _ ≤ a ^ (5/3 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
        _ ≤ C*d := hRel
        _ ≤ C*(C * Body.energy c k) := mul_le_mul_of_nonneg_left hDyad hCpos.le
        _ = _ := by ring
  change c.mass / C^2 * a ^ (3/2 : ℝ) ≤ (freeTotal c.hbar k).1
  rw [freeTotal_eq_mass_mul, show c.mass / C^2 * a ^ (3/2 : ℝ) =
    c.mass * (a ^ (3/2 : ℝ) / C^2) by ring]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hC2).mpr (by simpa only [mul_comm] using hLower)) hMass.le

end QG.Scalar.Fields
