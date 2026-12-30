import QG.Scalar.Laboratory.Resets.PathResetFirstPhase
import QG.Scalar.Laboratory.Resets.JoinedCubicEnergy

/-! Initial and first-phase bounds on the physical joined reset input. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Oscillator Approximation Witness
open private coordinateId coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private cBasis from QG.Scalar.Laboratory.Resets.JoinedHermite
open private normalizedLower from QG.Scalar.Laboratory.Resets.CoordinateLowerSector

private theorem coordinateVacuum_firstNumber (n : ℕ) :
    Graph (numberOp one_pos (coordinateId n) 1) (coordinateVacuum n) (coordinateVacuum n) := by
  apply (numberOp_graph one_pos (coordinateId n) 1 _ _).mpr
  intro a
  change (cBasis n).repr (cBasis n 0) a = (powerWeight 1 a : ℂ) * (cBasis n).repr (cBasis n 0) a
  rw [(cBasis n).repr_apply_apply, orthonormal_iff_ite.mp (cBasis n).orthonormal]
  by_cases h : a = 0
  · subst a
    norm_num [powerWeight, level_zero]
  · simp only [ite_eq_right h, mul_zero]

variable {c : Constants} {l : Layout} {r : ℝ} {n : ℕ}
variable (J : Split (oscillatorSpace n) (oscillatorSpace 4) (oscillatorSpace (n+4)))
  (hV : J.pair (coordinateVacuum n) (coordinateVacuum 4) = coordinateVacuum (n+4))
  (hW : ∀ (q p : Coord n) (u v : Coord 4),
    J.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
      J.right.pull (unitaryOp (H := oscillatorSpace 4) (weylCoord 1 u v)) =
        unitaryOp (H := oscillatorSpace (n+4)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))

include hV hW in
/-- The graph vector before the reset is the original vacuum paired with
the actual shifted memory number vector. -/
theorem pathResetPrefix_numberGraph (R : Reset l r c) {v : (oscillatorSpace 4).E}
    (hv : Graph (numberOp one_pos (coordinateId 4) 1) (pathPacketVector R) v) :
    Graph (numberOp one_pos (coordinateId (n+4)) 1) (coordL2 (pathResetPrefixSchwartz n R))
      (J.pair (coordinateVacuum n) v) := by
  have h := joinedNumberGraph_pair J (joinedHermite_pair J hV hW) (coordinateVacuum_firstNumber n) hv
  let T := pairWith (Records.swapLegs J) (coordinateVacuum n)
  let u : (oscillatorSpace 4).E := pathPacketVector R
  have he : J.pair (coordinateVacuum n) u +
      J.pair (coordinateVacuum n) (v-u) = J.pair (coordinateVacuum n) v := by
    change T u + T (v-u) = T v
    rw [← T.map_add, add_sub_cancel]
  erw [he, pathResetPrefixInput_schwartz R J hV hW] at h
  exact h

include hV hW in
/-- The first field phase creates only the differentiated kernel energy
on the joined vacuum and packet. The exact packet graph norm is
independent of the number of field modes. -/
theorem pathResetFirstPhase_energyBound {d : ℕ} (R : Reset l r c)
    (G : Fin n → Fin n → ℂ) (C : Fin d → Fin n → ℂ)
    (hC : ∀ i j, G i j = ∑ k, star (C k i) * C k j)
    (B : CoordinateCubic n) (hB : CubicSymmetric B) (t : ℝ) {v : (oscillatorSpace 4).E}
    (hv : Graph (numberOp one_pos (coordinateId 4) 1) (pathPacketVector R) v) :
    let f := cubicPhaseSchwartz (padCoordinateCubic 4 B) t (pathResetPrefixSchwartz n R)
    let K := (∑ i, ∑ j, G i j *
      ((18 * t ^ 2 * ∑ a : Fin n, ∑ k : Fin n, B i a k * B j a k : ℝ) : ℂ)).re
    (∑ i, ∑ j, G i j * ⟪normalizedLower (Fin.castAdd 4 i) f, normalizedLower (Fin.castAdd 4 j) f⟫_ℂ).re ≤
      36 * K * ‖v‖ ^ 2 := by
  intro f K
  have h := joinedCubicEnergy_bound G C hC B hB t (pathResetPrefixSchwartz n R)
    (pathResetPrefix_numberGraph J hV hW R hv)
  dsimp only at h
  simp only [pathResetPrefix_lower_zero J hV hW R, inner_zero_left, mul_zero,
    Finset.sum_const_zero, Complex.zero_re, zero_add] at h
  have hvac : ‖coordinateVacuum n‖ = 1 := (cBasis n).orthonormal.norm_eq_one 0
  erw [Witness.pairNorm J (coordinateVacuum n) v, hvac, one_mul] at h
  exact h

end QG.Scalar.Laboratory
