import QG.Scalar.Laboratory.Communication.WorkingSpace.OccupationSeries
import QG.Scalar.Laboratory.Controls.LabFreshCalibration

/-! The original pressed and record writers have the same occupation
growth bound, uniformly in the addresses and the loaded letter. -/

noncomputable section
open scoped BigOperators

namespace QG.Scalar.Measurements.Laboratory.OccupationSeries

open ScalarModel ScalarModel.Lab Canonical.Timing QG.Scalar.Laboratory

variable {ι : Type} [Fintype ι]

def growth (ι : Type) [Fintype ι] : ℝ := 2 + Fintype.card ι

theorem growth_ge_one : 1 ≤ growth ι := by
  unfold growth
  linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]

def WeightControlled (f : (ι → ℕ) → ι → ℕ) : Prop :=
  ∀ a, wt a ≤ wt (f a) ∧ wt (f a) ≤ growth ι * wt a

private theorem weightControlled_of_coordinate {f : (ι → ℕ) → ι → ℕ}
    (h : ∀ a i, a i ≤ f a i ∧ f a i ≤ 2 * a i + 1) : WeightControlled f := by
  intro a
  have hLower : (∑ i, (a i : ℝ)) ≤ ∑ i, (f a i : ℝ) :=
    Finset.sum_le_sum (fun i _ => Nat.cast_le.mpr (h a i).1)
  have hUpper : (∑ i, (f a i : ℝ)) ≤ ∑ i, (2 * (a i : ℝ) + 1) := by
    apply Finset.sum_le_sum
    intro i _
    exact_mod_cast (h a i).2
  refine ⟨add_le_add le_rfl hLower, ?_⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at hUpper
  have hNonneg : 0 ≤ (∑ i, (a i : ℝ)) :=
    Finset.sum_nonneg (fun i _ => Nat.cast_nonneg (a i))
  have hCard : 0 ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
  unfold wt growth
  nlinarith only [hUpper, mul_nonneg hCard hNonneg]

theorem pressed_weight (I : Rails ι) (hI : live I) (l : Lab.Letter) :
    WeightControlled (pressed I l) := by
  classical
  apply weightControlled_of_coordinate
  intro a i
  by_cases hi : i ∈ Set.range (Function.uncurry I)
  · obtain ⟨⟨t, b⟩, rfl⟩ := hi
    change a (I t b) ≤ pressed I l a (I t b) ∧ pressed I l a (I t b) ≤ 2 * a (I t b) + 1
    rw [labPressed_apply_rail I hI]
    have hDigit : bits l t b ≤ 1 := by
      have := (if t then l.2 else l.1).isLt
      cases b <;> simp only [bits, digit, Bool.false_eq_true, ↓reduceIte] <;> omega
    omega
  · rw [labPressed_apply_off_rails I l a hi]
    omega

theorem loadRecord_weight (W : Writers ι) (last : Bool)
    (hW : Function.Injective (Function.uncurry (W last))) (l : Flag) :
    WeightControlled (loadRecord W last l) := by
  classical
  apply weightControlled_of_coordinate
  intro a i
  by_cases hi : i ∈ recordAddresses W last
  · obtain ⟨⟨b, j⟩, rfl⟩ := hi
    change a (W last b j) ≤ loadRecord W last l a (W last b j) ∧
      loadRecord W last l a (W last b j) ≤ 2 * a (W last b j) + 1
    rw [labLoadRecord_apply W last hW]
    have hDigit : recordDigit b j l ≤ 1 := by
      cases l with
      | none => simp [recordDigit]
      | some k => simp only [recordDigit]; split_ifs <;> omega
    omega
  · rw [labLoadRecord_off W last l a hi]
    omega

end QG.Scalar.Measurements.Laboratory.OccupationSeries
