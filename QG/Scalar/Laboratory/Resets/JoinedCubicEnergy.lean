import QG.Scalar.Laboratory.Resets.PaddedCubic
import QG.Scalar.Laboratory.Resets.ResetEnergyRows

/-! The finite second-phase energy on an arbitrary joined coordinate column. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Boson
open private coordL2 coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber
open private normalizedLower from QG.Scalar.Laboratory.Resets.CoordinateLowerSector

private theorem lowerJoinedCubic_row {n m : ℕ} (B : CoordinateCubic n) (t : ℝ)
    (C : Fin n → ℂ) (f : SchwartzMap (Coord (n+m)) ℂ) :
    let P := padCoordinateCubic m B
    (∑ i, C i • normalizedLower (Fin.castAdd m i) (cubicPhaseSchwartz P t f)) =
      coordinateCubicMultiplier P t (∑ i, C i • normalizedLower (Fin.castAdd m i) f) +
        cubicLowerRow P t (padCubicDerivativeRow m C) f := by
  intro P
  let lower (i : Fin n) (u : SchwartzMap (Coord (n+m)) ℂ) : Osc (n+m) :=
    normalizedLower (Fin.castAdd m i) u
  change (∑ i, C i • lower i (cubicPhaseSchwartz P t f)) =
    coordinateCubicMultiplier P t (∑ i, C i • lower i f) + _
  have he (i : Fin n) : lower i (cubicPhaseSchwartz P t f) =
      coordinateCubicMultiplier P t (lower i f) +
        coordL2 (cubicLowerDifference P t (Fin.castAdd m i) f) := by
    have hPhase : coordL2 (cubicPhaseSchwartz P t (coordinateLowerSchwartz (Fin.castAdd m i) f)) =
        coordinateCubicMultiplier P t (lower i f) := by
      rw [show coordL2 (cubicPhaseSchwartz P t (coordinateLowerSchwartz (Fin.castAdd m i) f)) =
        coordinateCubicMultiplier P t (coordL2 (coordinateLowerSchwartz (Fin.castAdd m i) f))
        from cubicPhaseSchwartz_toLp P t _]
      exact congrArg (coordinateCubicMultiplier P t) (coordinateLowerSchwartz_toLp _ _)
    rw [cubicLowerDifference_toLp, hPhase]
    change _ = _ + (lower i (cubicPhaseSchwartz P t f) - _)
    abel
  have hRow : cubicLowerRow P t (padCubicDerivativeRow m C) f =
      ∑ i, C i • coordL2 (cubicLowerDifference P t (Fin.castAdd m i) f) := by
    rw [cubicLowerRow, Fin.sum_univ_add]
    simp
  rw [hRow]
  simp only [he, smul_add, Finset.sum_add_distrib, map_sum, map_smul]

/-- The exact padded left phase increases the joined field lowering energy
by a controlled kernel term on the actual maximal graph. The full Gram,
including its off-diagonal entries, weights both field energy terms. -/
theorem joinedCubicEnergy_bound {n m r : ℕ} (G : Fin n → Fin n → ℂ)
    (C : Fin r → Fin n → ℂ) (hC : ∀ i j, G i j = ∑ k, star (C k i) * C k j)
    (B : CoordinateCubic n) (hB : CubicSymmetric B) (t : ℝ)
    (f : SchwartzMap (Coord (n+m)) ℂ) {w : Osc (n+m)}
    (hw : Graph (numberOp one_pos (coordinateId (n+m)) 1) (coordL2 f) w) :
    let g := cubicPhaseSchwartz (padCoordinateCubic m B) t f
    let E (u : SchwartzMap (Coord (n+m)) ℂ) := (∑ i, ∑ k, G i k *
      ⟪normalizedLower (Fin.castAdd m i) u, normalizedLower (Fin.castAdd m k) u⟫_ℂ).re
    let K := (∑ i, ∑ j, G i j *
      ((18 * t ^ 2 * ∑ a : Fin n, ∑ d : Fin n, B i a d * B j a d : ℝ) : ℂ)).re
    E g ≤ 2 * E f + 36 * K * ‖w‖ ^ 2 := by
  intro g E K
  have hG (v : SchwartzMap (Coord (n+m)) ℂ) : E v =
      ∑ k, ‖∑ i, C k i • normalizedLower (Fin.castAdd m i) v‖ ^ 2 :=
    resetEnergyRows_norm G C hC _
  let P := padCoordinateCubic m B
  let D (k : Fin r) := cubicLowerRow P t (padCubicDerivativeRow m (C k)) f
  have hD : ∑ k, ‖D k‖ ^ 2 ≤ 36 * (∑ k, wickKernelSq (cubicDerivativeKernel B t (C k))) * ‖w‖ ^ 2 := by
    have h := cubicLowerRows_bound_of_graph P (padCoordinateCubic_symmetric B hB) t
      (fun k => padCubicDerivativeRow m (C k)) f hw
    simpa only [D, P, padCoordinateCubic_derivativeRowsSq] using h
  have hK : K = 2 * (∑ k, wickKernelSq (cubicDerivativeKernel B t (C k))) :=
    (resetEnergyRows_kernelMass G C hC B t).symm
  calc
    E g ≤ ∑ k, 2 * (‖∑ i, C k i • normalizedLower (Fin.castAdd m i) f‖ ^ 2 + ‖D k‖ ^ 2) := by
      rw [hG]
      apply Finset.sum_le_sum
      intro k _
      rw [show (∑ i, C k i • normalizedLower (Fin.castAdd m i) g) =
          coordinateCubicMultiplier P t (∑ i, C k i • normalizedLower (Fin.castAdd m i) f) + D k
          from lowerJoinedCubic_row B t (C k) f]
      let a := coordinateCubicMultiplier P t (∑ i, C k i • normalizedLower (Fin.castAdd m i) f)
      have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a (D k)) 2
      have he : ‖a‖ = ‖∑ i, C k i • normalizedLower (Fin.castAdd m i) f‖ :=
        (coordinateCubicMultiplier P t).norm_map _
      change ‖a + D k‖ ^ 2 ≤ _
      rw [← he]
      nlinarith only [h, sq_nonneg (‖a‖ - ‖D k‖)]
    _ ≤ _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← hG, hK]
      have h := mul_le_mul_of_nonneg_left hD (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [h]

end QG.Scalar.Laboratory
