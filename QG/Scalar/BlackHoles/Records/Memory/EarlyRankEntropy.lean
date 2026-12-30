import QG.Scalar.BlackHoles.Records.Memory.PhysicalCentralPeakAllDates
import QG.Scalar.BlackHoles.Records.Memory.Entropy

/-! Entropy from a high-probability finite-rank space on a charged cut. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Records
open ScalarModel ScalarModel.RecordTape Witness Recognition

private theorem entropyWeight_sum_le_typical_rank {ι : Type} [Fintype ι]
    (p : ι → ℝ) (hp : ∀ j, 0 ≤ p j) (hpsum : ∑ j, p j = 1)
    (good : Finset ι) (hgood : good.Nonempty) {e : ℝ}
    (hfail : ∑ j ∈ goodᶜ, p j ≤ e) :
    ∑ j, entropyWeight (p j) ≤
      Real.log 2 + Real.log (good.card : ℝ) + e * Real.log (Fintype.card ι : ℝ) := by
  have hgood₀ : 0 < (good.card : ℝ) := Nat.cast_pos.mpr hgood.card_pos
  have hn : 0 < (Fintype.card ι : ℝ) := hgood₀.trans_le (by exact_mod_cast Finset.card_le_univ good)
  have hglog : 0 ≤ Real.log (good.card : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hgood.card_pos)
  have hnlog : 0 ≤ Real.log (Fintype.card ι : ℝ) := Real.log_nonneg (by
    exact_mod_cast hgood.card_pos.trans_le (Finset.card_le_univ good))
  let q : ι → ℝ := fun j =>
    if j ∈ good then 1 / (2 * (good.card : ℝ)) else 1 / (2 * (Fintype.card ι : ℝ))
  have hqpos (j : ι) : 0 < q j := by dsimp [q]; split <;> positivity
  have hqsum : ∑ j, q j ≤ 1 := by
    rw [← Finset.sum_add_sum_compl good q]
    have hleft : ∑ j ∈ good, q j = good.card * (1 / (2 * (good.card : ℝ))) := by
      simp [q, Finset.sum_congr rfl (fun j hj => ite_eq_left hj)]
    have hright : ∑ j ∈ goodᶜ, q j = goodᶜ.card * (1 / (2 * (Fintype.card ι : ℝ))) := by
      calc
        _ = ∑ j ∈ goodᶜ, (1 / (2 * (Fintype.card ι : ℝ))) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          exact ite_eq_right (Finset.mem_compl.mp hj)
        _ = _ := by simp
    rw [hleft, hright]
    have hcard : (goodᶜ.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ goodᶜ
    have h₁ : (good.card : ℝ) * (1 / (2 * (good.card : ℝ))) = 1 / 2 := by field_simp
    have h₂ : (goodᶜ.card : ℝ) * (1 / (2 * (Fintype.card ι : ℝ))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity : 0 < 2 * (Fintype.card ι : ℝ))
        (by norm_num : (0 : ℝ) < 2)]
      linarith only [hcard]
    linarith only [h₁, h₂]
  let cost : ι → ℝ := fun j =>
    Real.log 2 + Real.log (good.card : ℝ) +
      if j ∈ good then 0 else Real.log (Fintype.card ι : ℝ)
  have hlog (j : ι) : -Real.log (q j) ≤ cost j := by
    by_cases hj : j ∈ good
    · simp only [q, cost, ite_eq_left hj, add_zero, one_div, Real.log_inv, neg_neg,
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hgood₀.ne']
      exact le_rfl
    · simp only [q, cost, ite_eq_right hj, one_div, Real.log_inv, neg_neg,
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn.ne']
      linarith only [hglog]
  have hweight : ∑ j, entropyWeight (p j) ≤ ∑ j, (q j - p j + p j * cost j) := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hterm := add_entropyWeight_le (hp j) (hqpos j)
    have hle := mul_le_mul_of_nonneg_left (hlog j) (hp j)
    linarith only [hterm, hle]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hpsum] at hweight
  have hcost : (∑ j, p j * cost j) =
      Real.log 2 + Real.log (good.card : ℝ) +
        (∑ j ∈ goodᶜ, p j) * Real.log (Fintype.card ι : ℝ) := by
    simp only [cost, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hpsum, one_mul]
    rw [show (∑ j, p j * if j ∈ good then 0 else Real.log (Fintype.card ι : ℝ)) =
        ∑ j ∈ goodᶜ, p j * Real.log (Fintype.card ι : ℝ) by
      rw [← Finset.sum_add_sum_compl good (fun j => p j *
        if j ∈ good then 0 else Real.log (Fintype.card ι : ℝ))]
      have ha : ∑ j ∈ good, p j * (if j ∈ good then 0 else Real.log (Fintype.card ι : ℝ)) = 0 :=
        Finset.sum_eq_zero (fun j hj => by simp [hj])
      rw [ha, zero_add]
      exact Finset.sum_congr rfl (fun j hj => by simp [Finset.mem_compl.mp hj])]
    rw [← Finset.sum_mul]
  rw [hcost] at hweight
  linarith only [hweight, hqsum, mul_le_mul_of_nonneg_right hfail hnlog]

/-- A basis-aligned finite-rank test with failure e contributes a log rank
on success and e times the charged log dimension on the whole cut. -/
theorem entropy_le_typical_rank {H : Hilbert} [FiniteDimensional ℂ H.E]
    {ι : Type} [Fintype ι] (ρ : State H) (b : OrthonormalBasis ι ℂ H.E)
    (good : Finset ι) (hgood : good.Nonempty) {e : ℝ}
    (hfail : ∑ j ∈ goodᶜ, basisProb ρ b j ≤ e) :
    entropy ρ ≤ Real.log 2 + Real.log (good.card : ℝ) +
      e * Real.log (Module.finrank ℂ H.E : ℝ) := by
  rw [Module.finrank_eq_card_basis b.toBasis]
  exact (entropy_le_measurement (finiteEntropy ρ) b).trans
    (entropyWeight_sum_le_typical_rank (basisProb ρ b) (basisProb_nonneg ρ b)
      (basisProb_sum ρ b) good hgood hfail)

end QG.Scalar.Records
