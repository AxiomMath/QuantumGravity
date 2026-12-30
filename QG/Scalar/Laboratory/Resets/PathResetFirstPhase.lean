import QG.Scalar.Laboratory.Resets.JoinedNumberGraph
import QG.Scalar.Laboratory.Paths.PathPacketNumber
import QG.Scalar.Laboratory.Resets.PathResetPrefixProfile

/-! The first physical reset phase with the installed packet on every prefix. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Oscillator Approximation Witness
open private cBasis joinStep_left from QG.Scalar.Laboratory.Resets.JoinedHermite
open private normalizedLower normalizedLower_coeff from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private coordinateId coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber

variable {c : Constants} {l : Layout} {r : ℝ} {n : ℕ}
variable (J : Split (oscillatorSpace n) (oscillatorSpace 4) (oscillatorSpace (n+4)))
  (hV : J.pair (coordinateVacuum n) (coordinateVacuum 4) = coordinateVacuum (n+4))
  (hW : ∀ (q p : Coord n) (u v : Coord 4),
    J.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
      J.right.pull (unitaryOp (H := oscillatorSpace 4) (weylCoord 1 u v)) =
        unitaryOp (H := oscillatorSpace (n+4)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))

include hV hW in
/-- Field lowering annihilates the exact joined vacuum and packet before
the first reset phase, even though the memory packet is not a vacuum. -/
theorem pathResetPrefix_lower_zero (R : Reset l r c) (i : Fin n) :
    normalizedLower (Fin.castAdd 4 i) (pathResetPrefixSchwartz n R) = 0 := by
  apply (cBasis (n+4)).repr.injective
  apply Subtype.ext
  funext k
  obtain ⟨⟨a,b⟩,rfl⟩ := (joinOccupationEquiv n 4).surjective k
  change (cBasis (n+4)).repr (normalizedLower (Fin.castAdd 4 i) (pathResetPrefixSchwartz n R))
    (joinOccupation a b) = (cBasis (n+4)).repr 0 (joinOccupation a b)
  rw [map_zero]
  change (cBasis (n+4)).repr _ (joinOccupation a b) = 0
  rw [(cBasis (n+4)).repr_apply_apply, normalizedLower_coeff]
  have hStep : a + step i ≠ 0 := by
    intro h
    have hi := congrFun h i
    simp [step] at hi
  have hc : ⟪cBasis n (a + step i), coordinateVacuum n⟫_ℂ = 0 := by
    change ⟪cBasis n (a + step i), cBasis n 0⟫_ℂ = 0
    rw [orthonormal_iff_ite.mp (cBasis n).orthonormal, ite_eq_right hStep]
  change _ * ⟪cBasis (n+4) (joinOccupation a b + step (Fin.castAdd 4 i)),
    (show (oscillatorSpace (n+4)).E from coordL2 (pathResetPrefixSchwartz n R))⟫_ℂ = 0
  have hInput : (show (oscillatorSpace (n+4)).E from coordL2 (pathResetPrefixSchwartz n R)) =
      J.pair (coordinateVacuum n) (pathPacketVector R) :=
    (pathResetPrefixInput_schwartz R J hV hW).symm
  erw [← joinStep_left, ← joinedHermite_pair J hV hW, hInput, J.inner, hc, zero_mul, mul_zero]

include hV hW in
/-- The padded first phase on the joined Schwartz column is the exact
physical field-only phase acting on the same packet. -/
theorem pathResetFirstPhase_column (R : Reset l r c) (B : CoordinateCubic n) (t : ℝ) :
    coordL2 (cubicPhaseSchwartz (padCoordinateCubic 4 B) t (pathResetPrefixSchwartz n R)) =
      J.pair (coordinateCubicPhase B t) (pathPacketVector R) := by
  have h := DFunLike.congr_fun (padCoordinateCubic_leftAmplification J hV hW B t)
    (J.pair (coordinateVacuum n) (pathPacketVector R))
  erw [J.first] at h
  change J.pair (coordinateCubicMultiplier B t (coordinateVacuum n)) (pathPacketVector R) =
    coordinateCubicMultiplier (padCoordinateCubic 4 B) t (J.pair (coordinateVacuum n) (pathPacketVector R)) at h
  rw [coordinateCubicMultiplier_vacuum, pathResetPrefixInput_schwartz R J hV hW] at h
  exact (cubicPhaseSchwartz_toLp _ _ _).trans h.symm

include hV hW in
/-- The first phase has a maximal `1+N` graph in every regulator, with
one fixed graph cost for the original memory packet. -/
theorem pathResetFirstPhase_numberBound (R : Reset l r c) (B : CoordinateCubic n)
    (hB : CubicSymmetric B) (t : ℝ) {v : Osc 4}
    (hv : Graph (numberOp one_pos (coordinateId 4) 1) (pathPacketVector R) v) :
    ∃ w : Osc (n+4), Graph (numberOp one_pos (coordinateId (n+4)) 1)
      (coordL2 (cubicPhaseSchwartz (padCoordinateCubic 4 B) t (pathResetPrefixSchwartz n R))) w ∧
      ‖w‖ ≤ 1 + 36 * |t| * Real.sqrt (cubicCoefficientSq B) +
        972 * t ^ 2 * cubicCoefficientSq B + ‖v - pathPacketVector R‖ := by
  erw [pathResetFirstPhase_column J hV hW R B t]
  obtain ⟨w,hw,hb⟩ := joinedCubicVacuum_numberBound J (joinedHermite_pair J hV hW) B hB t hv
  refine ⟨w,hw,hb.trans_eq ?_⟩
  have hPhase : ‖coordinateCubicPhase B t‖ = 1 := by
    rw [← coordinateCubicMultiplier_vacuum]
    exact ((coordinateCubicMultiplier B t).norm_map (coordinateVacuum n)).trans
      ((cBasis n).orthonormal.norm_eq_one 0)
  erw [pathPacketVector_norm R, hPhase, mul_one, one_mul]
  rfl

end QG.Scalar.Laboratory
