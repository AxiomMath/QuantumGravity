import QG.Scalar.Measurements.Stations.Readout.StationRowExchange

noncomputable section

open QG.Canonical.StationFlags
open scoped Classical Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Measurements.Stations

open private stationHilbertSchmidt_nonneg
  from QG.Scalar.Measurements.Stations.Readout.StationRowIdeal
open private stationRowSolve_hs_sub
  from QG.Scalar.Measurements.Stations.Readout.StationRowSolve

set_option autoImplicit false

/-- The chronological slot output and every prefix of the row exchange are uniformly
bounded, with operator and Hilbert–Schmidt error bounds relative to the aligned frame. -/
theorem stationRowStability {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
      (A G : Matrix (AxisIndex α) (AxisIndex β) ℝ),
    symplecticAdjoint A * A = 1 → ‖A‖ ≤ M → ‖G‖ ≤ M →
    ∀ (r : AxisIndex β → ℕ) (k : ℕ), (∀ i, r i < 2^k) →
    ∀ {δ ν : ℝ}, ‖G-A‖ ≤ δ → δ ≤ ν → (k:ℝ)*(2*M*δ) ≤ ν → ν ≤ 1/2 →
    ∀ (x : ℕ → Matrix (AxisIndex α) γ ℝ) (z : Matrix (AxisIndex β) γ ℝ),
    ‖x 0‖ ≤ M → ‖z‖ ≤ M →
    (∀ n, x (n+1) = x n + G * stationRowBlock r n * (z - symplecticAdjoint G * x n)) →
    let y := Matrix.of fun i j => (symplecticAdjoint G * x (r i)) i j
    let y₀ := symplecticAdjoint A * x 0
    let x₀ := fun n => x 0 + A * Matrix.diagonal (fun i => if r i < n then (1:ℝ) else 0) * (z - y₀)
    ‖y‖ ≤ C ∧ ‖y-y₀‖ ≤ C*ν ∧
      stationHilbertSchmidt (y-y₀) ≤ C*stationHilbertSchmidt (G-A) ∧
    ∀ n, ‖x n‖ ≤ C ∧ ‖x n-x₀ n‖ ≤ C*ν ∧
      stationHilbertSchmidt (x n-x₀ n) ≤ C*stationHilbertSchmidt (G-A) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  let B := M + M * M
  let L := 2 * (M + 2 * M * B)
  let K := B + M * L
  let Y := M * M + L
  let X := M + M * (B + L)
  let C := 1 + L + K + Y + X
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hCL : L ≤ C := by dsimp only [C]; linarith
  have hCK : K ≤ C := by dsimp only [C]; linarith
  have hCY : Y ≤ C := by dsimp only [C]; linarith
  have hCX : X ≤ C := by dsimp only [C]; linarith
  refine ⟨C, ?_, ?_⟩
  · dsimp only [C]
    linarith
  intro α β γ _ _ _ A G hA ha hg r k hr δ ν hd hδ hk hν x z hx hz hrec y y₀ x₀
  let D := stationRowLower r (symplecticAdjoint G * G - 1)
  let P (n : ℕ) : Matrix (AxisIndex β) (AxisIndex β) ℝ :=
    Matrix.diagonal fun i => if r i < n then 1 else 0
  have hP (n : ℕ) : ‖P n‖ ≤ 1 := by
    dsimp only [P]
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    split <;> simp
  have hν0 : 0 ≤ ν := ((norm_nonneg _).trans hd).trans hδ
  have hΔ : ‖G - A‖ ≤ ν := hd.trans hδ
  have hΔHS := stationHilbertSchmidt_nonneg (G - A)
  obtain ⟨hD, hDHS, hInv⟩ := stationRowSolve A G hA ha hg hd r k hr
  obtain ⟨hUnit, hi⟩ := hInv (hk.trans hν)
  obtain ⟨_, hPrefix, _, hOutput⟩ := stationRowExchange G r x z hrec
  have hy : y = (1 + D)⁻¹ * (symplecticAdjoint G * x 0 + D * z) := hOutput hUnit
  obtain ⟨_, hyOp, _, hyHS, _⟩ := stationRowSolve_outputs A G D hUnit hi (x 0) z
  rw [← hy] at hyOp hyHS
  have hy₀ : ‖y₀‖ ≤ M * M := by
    calc
      _ ≤ ‖symplecticAdjoint A‖ * ‖x 0‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ _ := by rw [stationPulseSharpNorm]; exact mul_le_mul ha hx (norm_nonneg _) hM0
  have hResidual : ‖z - y₀‖ ≤ B := (norm_sub_le _ _).trans (add_le_add hz hy₀)
  have hRowOp : ‖y - y₀‖ ≤ L * ν := by
    calc
      _ ≤ 2 * (‖G - A‖ * ‖x 0‖ + ‖D‖ * ‖z - y₀‖) := hyOp
      _ ≤ 2 * (ν * M + ν * B) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul hΔ hx (norm_nonneg _) hν0)
            (mul_le_mul (hD.trans hk) hResidual (norm_nonneg _) hν0)) (by norm_num)
      _ = (2 * (M + B)) * ν := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hν0
        dsimp only [L]
        have hTwo : 1 ≤ 2 * M := by linarith
        nlinarith only [mul_le_mul_of_nonneg_right hTwo hB]
  have hRowHS : stationHilbertSchmidt (y - y₀) ≤ L * stationHilbertSchmidt (G - A) := by
    calc
      _ ≤ 2 * (stationHilbertSchmidt (G - A) * ‖x 0‖ +
          stationHilbertSchmidt D * ‖z - y₀‖) := hyHS
      _ ≤ 2 * (stationHilbertSchmidt (G - A) * M +
          (2 * M * stationHilbertSchmidt (G - A)) * B) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hx hΔHS)
            (mul_le_mul hDHS hResidual (norm_nonneg _) (by positivity))) (by norm_num)
      _ = _ := by dsimp only [L]; ring
  have hRowDiff : ‖y - y₀‖ ≤ L :=
    hRowOp.trans (mul_le_of_le_one_right hL (hν.trans (by norm_num)))
  have hRowBound : ‖y‖ ≤ Y := by
    rw [← sub_add_cancel y y₀]
    exact (norm_add_le _ _).trans ((add_le_add hRowDiff hy₀).trans_eq (by dsimp [Y]; ring))
  have hActualResidual : ‖z - y‖ ≤ B + L := by
    rw [show z - y = (z - y₀) - (y - y₀) by abel]
    exact (norm_sub_le _ _).trans (add_le_add hResidual hRowDiff)
  refine ⟨hRowBound.trans hCY, hRowOp.trans (mul_le_mul_of_nonneg_right hCL hν0),
    hRowHS.trans (mul_le_mul_of_nonneg_right hCL hΔHS), ?_⟩
  intro n
  have hPrefixEq : x n = x 0 + G * P n * (z - y) := hPrefix n
  have hDiff : x n - x₀ n = (G - A) * (P n * (z - y₀)) - G * (P n * (y - y₀)) := by
    rw [hPrefixEq]
    change (x 0 + G * P n * (z - y)) - (x 0 + A * P n * (z - y₀)) = _
    simp only [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hContract (W : Matrix (AxisIndex β) γ ℝ) : ‖P n * W‖ ≤ ‖W‖ :=
    (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hP n))
  have hContractHS (W : Matrix (AxisIndex β) γ ℝ) :
      stationHilbertSchmidt (P n * W) ≤ stationHilbertSchmidt W :=
    (stationRowIdeal _ _).1.trans
      (mul_le_of_le_one_left (stationHilbertSchmidt_nonneg _) (hP n))
  have hPrefixBound : ‖x n‖ ≤ X := by
    rw [hPrefixEq, Matrix.mul_assoc]
    calc
      _ ≤ ‖x 0‖ + ‖G * (P n * (z - y))‖ := norm_add_le _ _
      _ ≤ ‖x 0‖ + ‖G‖ * ‖P n * (z - y)‖ :=
        add_le_add le_rfl (Matrix.l2_opNorm_mul G (P n * (z - y)))
      _ ≤ _ := add_le_add hx (mul_le_mul hg ((hContract _).trans hActualResidual)
        (norm_nonneg _) hM0)
  have hPrefixOp : ‖x n - x₀ n‖ ≤ K * ν := by
    rw [hDiff]
    calc
      _ ≤ ‖(G - A) * (P n * (z - y₀))‖ + ‖G * (P n * (y - y₀))‖ := norm_sub_le _ _
      _ ≤ ‖G - A‖ * ‖P n * (z - y₀)‖ + ‖G‖ * ‖P n * (y - y₀)‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
      _ ≤ ν * B + M * (L * ν) :=
        add_le_add (mul_le_mul hΔ ((hContract _).trans hResidual) (norm_nonneg _) hν0)
          (mul_le_mul hg ((hContract _).trans hRowOp) (norm_nonneg _) hM0)
      _ = _ := by dsimp only [K]; ring
  have hPrefixHS : stationHilbertSchmidt (x n - x₀ n) ≤
      K * stationHilbertSchmidt (G - A) := by
    rw [hDiff]
    calc
      _ ≤ stationHilbertSchmidt ((G - A) * (P n * (z - y₀))) +
          stationHilbertSchmidt (G * (P n * (y - y₀))) := stationRowSolve_hs_sub _ _
      _ ≤ stationHilbertSchmidt (G - A) * ‖P n * (z - y₀)‖ +
          ‖G‖ * stationHilbertSchmidt (P n * (y - y₀)) :=
        add_le_add (stationRowIdeal _ _).2 (stationRowIdeal _ _).1
      _ ≤ stationHilbertSchmidt (G - A) * B + M * (L * stationHilbertSchmidt (G - A)) :=
        add_le_add (mul_le_mul_of_nonneg_left ((hContract _).trans hResidual) hΔHS)
          (mul_le_mul hg ((hContractHS _).trans hRowHS) (stationHilbertSchmidt_nonneg _) hM0)
      _ = _ := by dsimp only [K]; ring
  exact ⟨hPrefixBound.trans hCX, hPrefixOp.trans (mul_le_mul_of_nonneg_right hCK hν0),
    hPrefixHS.trans (mul_le_mul_of_nonneg_right hCK hΔHS)⟩

end QG.Scalar.Measurements.Stations
