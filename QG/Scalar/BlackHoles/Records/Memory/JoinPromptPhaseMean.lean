import QG.Scalar.BlackHoles.Records.Memory.JoinPromptGibbs

/-! The cost of the common prompt approximation and the extra phase modes. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel Witness Recognition

variable {H : Hilbert} [FiniteDimensional ℂ H.E]

private theorem promptResidual_vanishes (P : Submodule ℂ H.E) (S : Op H) {u : H.E} (hu : u ∈ P) :
    promptResidual P S u = 0 := by
  have hzero := promptSchurPrice_form P S u
  rw [promptSchurPrice_eq_zero P S hu, inner_zero_right, Complex.zero_re] at hzero
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hzero.symm)

private theorem promptResidual_norm_le (P : Submodule ℂ H.E) (S : Op H) (u : H.E) :
    ‖promptResidual P S u‖ ≤ ‖S u‖ := by
  exact Submodule.norm_starProjection_apply_le _ _

/-- On any finite spectator array the same prompt can be removed in all
columns. The weighted chart error pays its full heat norm. -/
theorem promptSchur_array_le {A : Type} [Fintype A] (P : Submodule ℂ H.E) (S : Op H)
    (u center prompt err : A → H.E) (hp : ∀ j, prompt j ∈ P)
    (hchart : ∀ j, u j = prompt j + center j + err j) :
    (∑ j, (⟪u j, promptSchurPrice P S (u j)⟫_ℂ).re) ≤
       2 * (∑ j, ‖S (center j)‖ ^ 2) + 2 * (∑ j, ‖S (err j)‖ ^ 2) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [promptSchurPrice_form, hchart j, map_add, map_add, promptResidual_vanishes P S (hp j), zero_add]
  have hn := (norm_add_le (promptResidual P S (center j)) (promptResidual P S (err j))).trans
    (add_le_add (promptResidual_norm_le P S _) (promptResidual_norm_le P S _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  nlinarith only [hsq, sq_nonneg (‖S (center j)‖ - ‖S (err j)‖)]

/-- Logarithmic phase prices have a normalized mean budget and a unit heat
trace on a polynomial list. The four-times Schur price pays both the
centered heat mean and the weighted prompt/transport error explicitly. -/
theorem promptSchur_array_paid_phase {A ψ : Type} [Fintype A] [Fintype ψ]
    (P : Submodule ℂ H.E) (S : Op H) (u center prompt err : A → H.E)
    (hp : ∀ j, prompt j ∈ P) (hchart : ∀ j, u j = prompt j + center j + err j)
    {R C K pop heat loss : ℝ} (hR : Real.exp 1 ≤ R) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hcard : (Fintype.card ψ : ℝ) ≤ R ^ C) (hpop : pop ≤ K * R)
    (hcenter : (∑ j, ‖S (center j)‖ ^ 2) ≤ heat + ((C + 1) * Real.log R) * pop)
    (hloss : (∑ j, ‖S (err j)‖ ^ 2) ≤ loss) :
    (∑ _ : ψ, Real.exp (-((C + 1) * Real.log R))) ≤ 1 ∧
      4 * (∑ j, (⟪u j, promptSchurPrice P S (u j)⟫_ℂ).re) / R ^ 2 ≤
        8 * (heat + loss) / R ^ 2 + 16 * K * (C + 1) * R ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨_, htrace, hphase⟩ := joinPhaseLogPrice_budgets (ψ := ψ) hR hC hK hcard hpop
  refine ⟨htrace, ?_⟩
  have hmean := (promptSchur_array_le P S u center prompt err hp hchart).trans
    (add_le_add (mul_le_mul_of_nonneg_left hcenter (by norm_num))
      (mul_le_mul_of_nonneg_left hloss (by norm_num)))
  calc
    _ ≤ 4 * (2 * (heat + ((C + 1) * Real.log R) * pop) + 2 * loss) / R ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmean (by norm_num)) (sq_nonneg R)
    _ = 8 * (heat + loss) / R ^ 2 + 8 * (((C + 1) * Real.log R) * pop / R ^ 2) := by ring
    _ ≤ _ := by nlinarith only [hphase]

end QG.Scalar.Records
