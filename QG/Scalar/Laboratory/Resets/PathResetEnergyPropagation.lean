import QG.Scalar.Laboratory.Resets.PathResetGraphBudget

/-! Propagate the full physical Gram through a rotation that fixes the tail rows. -/

noncomputable section
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Oscillator Approximation Witness Boson Recognition
open scoped InnerProductSpace
open private normalizedLower from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private coordinateId coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber

/-- Transport the original energy Gram with an error bounded by the
fixed physical head trace and the two reached graph norms. -/
theorem resetJoinedGraphEnergy_of_unchangedTail {m k d : ℕ}
    (b : WhiteBasis) {hbar : ℝ} (hh : 0 ≤ hbar)
    (he : ∀ i : Fin (m+k), b i.val ∈ whiteWeightedDomain (whiteGraphWeight hbar))
    (A : Fin d → Fin (m+k) → ℂ)
    (hA : ∀ i j, cylinderEnergyGram b hbar i j = ∑ a, star (A a i) * A a j)
    (U : Unitary (oscillatorSpace (m+k+4)) (oscillatorSpace (m+k+4)))
    (w z : (oscillatorSpace (m+k+4)).E)
    (hTail : ∀ j : Fin k, coordinateGraphLower (Fin.castAdd 4 (Fin.natAdd m j)) z =
      U (coordinateGraphLower (Fin.castAdd 4 (Fin.natAdd m j)) w)) :
    let G := cylinderEnergyGram (n := m+k) b hbar
    let trace := ∑ i : Fin m, (cylinderEnergyGram b hbar i i).re
    resetJoinedGraphEnergy G z ≤ 2 * resetJoinedGraphEnergy G w +
      2 * trace * ((m : ℝ) * (‖z‖ + ‖w‖) ^ 2) := by
  classical
  intro G trace
  let s := Finset.univ.image (Fin.castAdd k : Fin m → Fin (m+k))
  let d (i : Fin (m+k)) := coordinateGraphLower (Fin.castAdd 4 i) z -
    U (coordinateGraphLower (Fin.castAdd 4 i) w)
  have hs (i : Fin (m+k)) (hi : i ∉ s) :
      coordinateGraphLower (Fin.castAdd 4 i) z = U (coordinateGraphLower (Fin.castAdd 4 i) w) := by
    cases i using Fin.addCases with
    | left i => exact (hi (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)).elim
    | right i => exact hTail i
  have h := resetJoinedGraphEnergy_headChange G A hA U s w z hs
  dsimp only at h
  have hTrace : 0 ≤ trace := by
    apply Finset.sum_nonneg
    intro i _
    rw [cylinderEnergyGram_eq_whiteEnergy b hh i i (he (Fin.castAdd k i)) (he (Fin.castAdd k i))]
    let u := whiteEnergyMap hbar ⟨b i.val, he (Fin.castAdd k i)⟩
    exact (sq_nonneg ‖u‖).trans_eq (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u)
  have hd : (∑ i ∈ s, ‖d i‖ ^ 2) ≤ (m : ℝ) * (‖z‖ + ‖w‖) ^ 2 := calc
    _ ≤ ∑ _ ∈ s, (‖z‖ + ‖w‖) ^ 2 := Finset.sum_le_sum fun i _ => by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      exact (norm_sub_le _ _).trans (add_le_add (coordinateGraphLower_norm_le _ _)
        ((U.norm_map _).le.trans (coordinateGraphLower_norm_le _ _)))
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      congr 1
      change ((Finset.univ.image (Fin.castAdd k : Fin m → Fin (m+k))).card : ℝ) = (m : ℝ)
      rw [Finset.card_image_of_injective _ (Fin.castAdd_injective _ _), Finset.card_univ, Fintype.card_fin]
  rw [resetEnergy_headTrace b hbar] at h
  change resetJoinedGraphEnergy G z ≤ 2 * resetJoinedGraphEnergy G w +
    2 * trace * (∑ i ∈ s, ‖d i‖ ^ 2) at h
  exact h.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * trace by positivity)))

end QG.Scalar.Laboratory
