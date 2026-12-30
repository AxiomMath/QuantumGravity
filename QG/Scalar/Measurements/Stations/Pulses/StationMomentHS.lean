import QG.Scalar.Measurements.Stations.Pulses.StationMomentSum
import Mathlib.Analysis.Matrix.Normed

open scoped BigOperators Classical Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

variable {β ι : Type} [Fintype β] [Fintype ι]

private theorem stationMomentHS_restricted (A : Matrix (ι × Bool) (ι × Bool) ℝ)
    (p q : Bool) : Real.sqrt (∑ i : ι, ∑ j : ι, ‖A (j,q) (i,p)‖^2) ≤ ‖A‖ := by
  simp only [Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_sqrt
  rw [← Fintype.sum_prod_type' (fun i j : ι => ‖A (j,q) (i,p)‖^2),
    ← Fintype.sum_prod_type' (fun i j : ι × Bool => ‖A i j‖^2)]
  let embed (ij : ι × ι) : (ι × Bool) × (ι × Bool) := ((ij.2,q),(ij.1,p))
  refine Finset.sum_le_sum_of_injOn embed ?_ (Finset.subset_univ _) (fun _ _ => le_rfl)
    (fun ij _ _ => sq_nonneg ‖A ij.1 ij.2‖)
  intro u _ v _ huv
  exact Prod.ext (congrArg (fun w => w.2.1) huv) (congrArg (fun w => w.1.1) huv)

/-- A paired chronological moment sum is bounded by the product of Frobenius norms. -/
theorem stationMomentHS (hk : Fintype.card β ≤ 6)
    (M : β → Matrix (ι × Bool) (ι × Bool) ℝ)
    (z : (β × Bool → Bool) → (β × Bool → ι) → ℂ)
    {D : ℝ} (hD : 0 ≤ D) (hz : ∀ s x, ‖z s x‖ ≤ D)
    (hv : ∀ s x, ¬ stationMomentPaired x → z s x = 0) :
    ‖∑ s : β × Bool → Bool, ∑ x : β × Bool → ι,
      (∏ j, (M j (x (j,true),s (j,true)) (x (j,false),s (j,false)) : ℂ)) * z s x‖ ≤
        (2^12 * 12^12 * D) * ∏ j, ‖M j‖ := by
  have hslots : Fintype.card (β × Bool) ≤ 12 := by
    rw [Fintype.card_prod, Fintype.card_bool]
    omega
  have hmaskCard : Fintype.card (β × Bool → Bool) ≤ 2^12 := by
    rw [Fintype.card_fun, Fintype.card_bool]
    exact Nat.pow_le_pow_right Nat.zero_lt_two hslots
  have hpartitionCard : Fintype.card (β × Bool → β × Bool) ≤ 12^12 := by
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left hslots _).trans (Nat.pow_le_pow_right (by decide) hslots)
  have hmask : (Fintype.card (β × Bool → Bool) : ℝ) ≤ 2^12 := by exact_mod_cast hmaskCard
  have hpartition : (Fintype.card (β × Bool → β × Bool) : ℝ) ≤ 12^12 := by
    exact_mod_cast hpartitionCard
  have hpartition₀ : 0 ≤ (12:ℝ)^12 := pow_nonneg (by norm_num) _
  let P := ∏ j, ‖M j‖
  have hP : 0 ≤ P := Finset.prod_nonneg fun _ _ => norm_nonneg _
  let entries (s : β × Bool → Bool) (j : β) (i k : ι) := ‖M j (k,s (j,true)) (i,s (j,false))‖
  let term (s : β × Bool → Bool) (x : β × Bool → ι) : ℂ :=
    (∏ j, (M j (x (j,true),s (j,true)) (x (j,false),s (j,false)) : ℂ)) * z s x
  have hterm (s : β × Bool → Bool) (x : β × Bool → ι) :
      ‖term s x‖ ≤ (∏ j, entries s j (x (j,false)) (x (j,true))) * D := by
    simp only [term, norm_mul, Complex.norm_prod, Complex.norm_real, entries]
    exact mul_le_mul_of_nonneg_left (hz s x) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hsum (s : β × Bool → Bool) : ‖∑ x, term s x‖ ≤ (12^12 * D) * P := by
    have hfilter : (∑ x, term s x) = ∑ x with stationMomentPaired x, term s x := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro x hx hnot
      have hnotPaired : ¬ stationMomentPaired x := fun h => hnot (Finset.mem_filter.mpr ⟨hx, h⟩)
      simp [term, hv s x hnotPaired]
    let B := ∏ j, Real.sqrt (∑ i, ∑ k, (entries s j i k)^2)
    have hB₀ : 0 ≤ B := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    have hB : B ≤ P :=
      Finset.prod_le_prod₀ (fun _ _ => Real.sqrt_nonneg _)
        (fun j _ => stationMomentHS_restricted (M j) (s (j,false)) (s (j,true)))
    rw [hfilter]
    calc
      _ ≤ ∑ x with stationMomentPaired x, ‖term s x‖ := norm_sum_le _ _
      _ ≤ ∑ x with stationMomentPaired x,
          (∏ j, entries s j (x (j,false)) (x (j,true))) * D :=
        Finset.sum_le_sum fun x _ => hterm s x
      _ = (∑ x with stationMomentPaired x, ∏ j, entries s j (x (j,false)) (x (j,true))) * D :=
        (Finset.sum_mul ..).symm
      _ ≤ ((Fintype.card (β × Bool → β × Bool) : ℝ) * B) * D :=
        mul_le_mul_of_nonneg_right (stationMomentSum (entries s) (fun _ _ _ => norm_nonneg _)) hD
      _ ≤ (12^12 * P) * D :=
        mul_le_mul_of_nonneg_right (mul_le_mul hpartition hB hB₀ hpartition₀) hD
      _ = (12^12 * D) * P := by ac_rfl
  change ‖∑ s, ∑ x, term s x‖ ≤ (2^12 * 12^12 * D) * P
  calc
    _ ≤ ∑ s, ‖∑ x, term s x‖ := norm_sum_le _ _
    _ ≤ ∑ _ : β × Bool → Bool, (12^12 * D) * P := Finset.sum_le_sum fun s _ => hsum s
    _ = (Fintype.card (β × Bool → Bool) : ℝ) * ((12^12 * D) * P) := by simp [nsmul_eq_mul]
    _ ≤ 2^12 * ((12^12 * D) * P) :=
      mul_le_mul_of_nonneg_right hmask (mul_nonneg (mul_nonneg hpartition₀ hD) hP)
    _ = (2^12 * 12^12 * D) * P := by ac_rfl

end QG.Scalar.Measurements.Stations
