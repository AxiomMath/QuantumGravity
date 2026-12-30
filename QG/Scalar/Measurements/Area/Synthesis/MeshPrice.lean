import QG.Scalar.Measurements.Area.Synthesis.MeshGrid

/-! Price of the finite mesh and its normalized differences. -/

noncomputable section

open Finset QG.ScalarModel

namespace QG.Scalar.Measurements.Area.Synthesis

theorem mesh_grid_log_price {ι η α : Type} [Fintype ι] [DecidableEq ι] [Fintype η]
    {K : Hilbert} {N : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 2)
    (J : η → Finset α) (Left : (ι → MeshCoordinate N) → η → Op K)
    (C : (ι → MeshCoordinate N) → η → ℝ)
    (n : ℕ) (hJ : ∀ j, (J j).card ≤ n)
    (pGrid pChoice pStep pLeft pVertex : ℝ) (hp : 0 ≤
      Fintype.card ι * pGrid + pChoice + n * pStep + pLeft + pVertex)
    (hGrid : (2 * (N : ℝ) + 1) ≤ Real.exp pGrid)
    (hChoice : (Fintype.card η : ℝ) ≤ Real.exp pChoice)
    (hStep : 2 / δ ≤ Real.exp pStep)
    (hLeft : ∀ i j, ‖Left i j‖ ≤ Real.exp pLeft)
    (hC₀ : ∀ i j, 0 ≤ C i j) (hC : ∀ i j, C i j ≤ Real.exp pVertex) :
    Real.log (1 + ∑ i, ∑ j, ‖Left i j‖ * ((2 / δ) ^ (J j).card * C i j)) ≤
      Real.log 2 + (Fintype.card ι * pGrid + pChoice + n * pStep + pLeft + pVertex) := by
  let P := Fintype.card ι * pGrid + pChoice + n * pStep + pLeft + pVertex
  have hδb : 1 ≤ 2 / δ := (le_div_iff₀ hδ).2 (by simpa using hδ₁)
  have hc (i : ι → MeshCoordinate N) (j : η) :
      ‖Left i j‖ * ((2 / δ) ^ (J j).card * C i j) ≤
        Real.exp pLeft * ((Real.exp pStep)^n * Real.exp pVertex) := by
    have hh : (2 / δ) ^ (J j).card ≤ (Real.exp pStep)^n :=
      (pow_le_pow_right₀ hδb (hJ j)).trans (pow_le_pow_left₀ (by positivity) hStep _)
    exact mul_le_mul (hLeft i j) (mul_le_mul hh (hC i j) (hC₀ i j) (by positivity))
      (mul_nonneg (by positivity) (hC₀ i j)) (Real.exp_pos _).le
  have hGrid' : (Fintype.card (ι → MeshCoordinate N) : ℝ) ≤
      (Real.exp pGrid)^Fintype.card ι := by
    rw [mesh_card, Nat.cast_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity) hGrid _
  have hSum : (∑ i, ∑ j, ‖Left i j‖ * ((2 / δ) ^ (J j).card * C i j)) ≤ Real.exp P := by
    calc
      _ ≤ ∑ _ : ι → MeshCoordinate N, ∑ _ : η,
          Real.exp pLeft * ((Real.exp pStep)^n * Real.exp pVertex) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hc i j
      _ = Fintype.card (ι → MeshCoordinate N) *
          (Fintype.card η * (Real.exp pLeft * ((Real.exp pStep)^n * Real.exp pVertex))) := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (Real.exp pGrid)^Fintype.card ι *
          (Real.exp pChoice * (Real.exp pLeft * ((Real.exp pStep)^n * Real.exp pVertex))) := by gcongr
      _ = _ := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add,
          ← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp [P]
        ring
  have hSum₀ : 0 ≤ ∑ i, ∑ j, ‖Left i j‖ * ((2 / δ) ^ (J j).card * C i j) := by
    exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (hC₀ i j))
  have hOne : 1 ≤ Real.exp P := Real.one_le_exp_iff.mpr hp
  change Real.log _ ≤ Real.log 2 + P
  rw [← Real.log_exp P, ← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero _)]
  apply Real.log_le_log (by linarith)
  linarith

/-- Enlarge a fixed clipping box to a multiple of the mesh spacing,
losing at most one integer site on each side. -/
theorem mesh_grid_size_for_box {ρ A : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A) :
    ∃ N : ℕ, A ≤ ρ * N ∧ (2 * (N : ℝ) + 1) ≤ 2 * A / ρ + 3 := by
  let N := ⌈A / ρ⌉₊
  have hLo : A / ρ ≤ N := Nat.le_ceil _
  have hHi : (N : ℝ) < A / ρ + 1 := Nat.ceil_lt_add_one (div_nonneg hA hρ.le)
  refine ⟨N, ?_, ?_⟩
  · simpa only [mul_comm ρ] using (div_le_iff₀ hρ).mp hLo
  · linarith only [hHi, show 2 * A / ρ = 2 * (A / ρ) by ring]

theorem mesh_difference_step_price (p : ℝ) :
    2 / Real.exp (-p) = Real.exp (Real.log 2 + p) := by
  rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_neg, div_inv_eq_mul]

end QG.Scalar.Measurements.Area.Synthesis
