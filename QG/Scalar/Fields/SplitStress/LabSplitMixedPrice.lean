import QG.Scalar.Fields.SplitStress.LabSplitMarginal
import QG.Scalar.Fields.SplitStress.LabSplitHigherSchur

/-! The joint-energy Schur price of a mixed kernel dominated by a centre profile. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {H : Hilbert}

/-- One designated momentum on each side carries the centre profile.
The square of the remaining leg envelope is integrable, which gives
one inverse-cube bound for both Schur marginals. -/
theorem labSplit_mixed_price (S : Sectors H) {h : ℝ} (hh : 0 < h) {d e : ℕ} (hde : d + e ≤ 4)
    {F G : Space3 → ℝ} (hmF : Measurable F) (hmG : Measurable G) (hF : Integrable F)
    (hG : MemLp G 2 volume) (hF₀ : ∀ k, 0 ≤ F k) :
    ∃ C ≥ (0 : ℝ), ∀ (i : Fin d) (j : Fin e) (ρ : ℝ), 0 < ρ →
      ∀ (K : Modes d × Modes e → ℂ), Measurable K →
        (∀ p, ‖K p‖ ≤ F (ρ • ((∑ l, p.1.1 l) - ∑ l, p.2.1 l)) *
          (∏ l ∈ Finset.univ.erase i, G (p.1.1 l)) * ∏ l ∈ Finset.univ.erase j, G (p.2.1 l)) →
        ∃ T : Op H, ‖T‖ ≤ C * ρ^(-3 : ℤ) ∧
          ∀ v w, ⟪v,T w⟫_ℂ = normal S K v (graphInverse (S.jointEnergy h 1) 3 w) := by
  have hmG₂ : Measurable (fun k => G k ^ 2) := hmG.pow_const _
  have hG₂ : Integrable (fun k => G k ^ 2) := (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).1 hG
  obtain ⟨A, hA, hLeft⟩ := labSplit_marginal d hmF hmG₂ hF hG₂ hF₀ (fun _ => sq_nonneg _)
  obtain ⟨B, _, hRight⟩ := labSplit_marginal e hmF hmG₂ hF hG₂ hF₀ (fun _ => sq_nonneg _)
  let M := movingRemovalConstant d * movingRemovalConstant e
  let C := max A B
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  refine ⟨M * C, mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hC, ?_⟩
  intro i j ρ hρ K hK hDom
  let L (a : Modes d) := ∏ l ∈ Finset.univ.erase i, G (a.1 l)
  let R (b : Modes e) := ∏ l ∈ Finset.univ.erase j, G (b.1 l)
  let W (p : Modes d × Modes e) := F (ρ • ((∑ l, p.1.1 l) - ∑ l, p.2.1 l))
  let D (p : Modes d × Modes e) := W p * R p.2 ^ 2
  let E (p : Modes d × Modes e) := W p * L p.1 ^ 2
  have hmSum (n : ℕ) : Measurable (fun a : Modes n => ∑ l, a.1 l) :=
    Finset.measurable_fun_sum _ fun l _ => (measurable_pi_apply l).comp measurable_fst
  have hmW : Measurable W := hmF.comp ((measurable_const_smul ρ).comp
    (((hmSum d).comp measurable_fst).sub ((hmSum e).comp measurable_snd)))
  have hmL : Measurable L := Finset.measurable_fun_prod _ fun l _ =>
    hmG.comp ((measurable_pi_apply l).comp measurable_fst)
  have hmR : Measurable R := Finset.measurable_fun_prod _ fun l _ =>
    hmG.comp ((measurable_pi_apply l).comp measurable_fst)
  have hmD : Measurable D := hmW.mul ((hmR.comp measurable_snd).pow_const _)
  have hmE : Measurable E := hmW.mul ((hmL.comp measurable_fst).pow_const _)
  have hD₀ (p : Modes d × Modes e) : 0 ≤ D p := mul_nonneg (hF₀ _) (sq_nonneg _)
  have hE₀ (p : Modes d × Modes e) : 0 ≤ E p := mul_nonneg (hF₀ _) (sq_nonneg _)
  have hKD (p : Modes d × Modes e) : ‖K p‖ ^ 2 ≤ D p * E p := by
    calc
      _ ≤ (W p * L p.1 * R p.2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hDom p) 2
      _ = _ := by dsimp only [D, E]; ring
  have hWidth : 0 ≤ ρ^(-3 : ℤ) := zpow_nonneg hρ.le _
  have hRow (a : Modes d) : Integrable (fun b => D (a, b)) (dm e) ∧
      (∫ b, D (a, b) ∂dm e) ≤ C * ρ^(-3 : ℤ) := by
    have hMarg : Integrable (fun b => D (a, b)) (dm e) ∧ (∫ b, D (a, b) ∂dm e) ≤ B * ρ^(-3 : ℤ) := by
      simpa [D, W, R, Finset.prod_pow] using hRight j ρ hρ (∑ l, a.1 l) true
    exact ⟨hMarg.1, hMarg.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hWidth)⟩
  have hCol (b : Modes e) : Integrable (fun a => E (a, b)) (dm d) ∧
      (∫ a, E (a, b) ∂dm d) ≤ C * ρ^(-3 : ℤ) := by
    have hMarg : Integrable (fun a => E (a, b)) (dm d) ∧ (∫ a, E (a, b) ∂dm d) ≤ A * ρ^(-3 : ℤ) := by
      simpa [E, W, L, Finset.prod_pow] using hLeft i ρ hρ (∑ l, b.1 l) false
    exact ⟨hMarg.1, hMarg.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hWidth)⟩
  obtain ⟨T, hT, hEntry⟩ := labSplitHigherWeightedSchur_jointEnergy S hh hde hK hmD hD₀ hmE hE₀
    hKD (mul_nonneg hC hWidth) hRow hCol
  exact ⟨T, hT.trans_eq (mul_assoc M C _).symm, hEntry⟩

end QG.Scalar.Fields
