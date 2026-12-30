import QG.Scalar.Laboratory.Resets.PathResetPhasePowers
import QG.Scalar.Laboratory.Resets.PathResetPowerReindex
import QG.Scalar.Laboratory.Resets.PathResetWeightedMemory

/-! Simultaneous occupation control of both cubic phases and the original reset rotation. -/

noncomputable section
open scoped ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Oscillator Approximation Witness
open private coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber
open private sectionPower from QG.Scalar.Laboratory.Resets.PathResetPhasePowers

variable {c : Constants} {l : Layout} {r : ℝ}

/-- The two signed phases conjugate the rotation on the original
white prefix and the four installed memory modes. -/
def pathResetPowerColumn {n : ℕ} (R : Reset l r c) (B : CoordinateCubic n) (t : ℝ)
    (P : Split (oscillatorSpace n) pathMemory (oscillatorSpace (n+4)))
    (U : Unitary (oscillatorSpace (n+4)) (oscillatorSpace (n+4))) :
    (oscillatorSpace (n+4)).E :=
  let V := fun s => coordinateCubicMultiplier (padCoordinateCubic 4 B) s
  V t (U (V (-t) (P.pair (coordinateVacuum n) (pathPacketVector R))))

set_option maxHeartbeats 1000000 in
/-- The three-leg masses at d and 3d+1 suffice, with the second one
used at the incoming phase. The resulting bound is independent of L
and of the number of field modes added after the fixed head. -/
theorem pathResetPowerColumn_bound (R : Reset l r c) (b : WhiteBasis) (m : ℕ)
    (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ w i) (t : ℝ) {d : ℕ} (hd : 0 < d)
    (hMass : ∀ q : ℕ, ∃ D ≥ (0 : ℝ), ∀ (A : Shear c) {L : ℝ} (hL : 0 < L), 1 ≤ L → ∀ n,
      let B (i j k : Fin n) := resetMask (comovingResetCoeff A hL b) m i.val j.val k.val
      (∑ i, ∑ j, ∑ k, (w i.val^q * w j.val^q * w k.val^q * B i j k)^2) ≤ D / L)
    (U : Unitary (oscillatorSpace (m+4)) (oscillatorSpace (m+4)))
    {G : ℝ} (hG : 0 ≤ G)
    (hU : ∀ {x y}, Graph (numberOp one_pos (coordinateId (m+4)) (3*d+1)) x y →
      ∃ z, Graph (numberOp one_pos (coordinateId (m+4)) (3*d+1)) (U x) z ∧ ‖z‖ ≤ G * ‖y‖) :
    ∃ N ≥ (0 : ℝ), ∀ (A : Shear c) {L : ℝ} (hL : 0 < L), 1 ≤ L → ∀ (k : ℕ)
      (P : Split (oscillatorSpace (m+k)) pathMemory (oscillatorSpace (m+k+4)))
      (_ : P.pair (coordinateVacuum (m+k)) (coordinateVacuum 4) = coordinateVacuum (m+k+4))
      (_ : ∀ (q p : Coord (m+k)) (u v : Coord 4),
        P.left.pull (unitaryOp (H := oscillatorSpace (m+k)) (weylCoord 1 q p)) *
          P.right.pull (unitaryOp (H := pathMemory) (weylCoord 1 u v)) =
            unitaryOp (H := oscillatorSpace (m+k+4)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
      (C : Split (oscillatorSpace (m+4)) (oscillatorSpace k) (oscillatorSpace (m+4+k)))
      (_ : C.pair (coordinateVacuum (m+4)) (coordinateVacuum k) = coordinateVacuum (m+4+k))
      (_ : ∀ (q p : Coord (m+4)) (u v : Coord k),
        C.left.pull (unitaryOp (H := oscillatorSpace (m+4)) (weylCoord 1 q p)) *
          C.right.pull (unitaryOp (H := oscillatorSpace k) (weylCoord 1 u v)) =
            unitaryOp (H := oscillatorSpace (m+4+k)) (weylCoord 1 (joinCoord q u) (joinCoord p v))),
      let B (i j a : Fin (m+k)) := resetMask (comovingResetCoeff A hL b) m i.val j.val a.val
      ∃ z, Graph (sectionPower w (m+k) d)
        (pathResetPowerColumn R B t P (resetReindexedRotation C U)) z ∧ ‖z‖ ≤ N := by
  let s := 3*d+1
  obtain ⟨K, hK, hOut⟩ := hMass d
  obtain ⟨K', hK', hIn⟩ := hMass s
  obtain ⟨D, hD, hRotate⟩ :=
    resetReindexedRotation_weightedNumberPowerGraph w hw m s U hG hU
  obtain ⟨M, hM, hPacket⟩ := pathPacket_weightedNumberPowerGraph R (3*s+1)
  let X := Real.sqrt (oneDateCubicEnergyPrice d t (ENNReal.ofReal K)).toReal
  let Y := Real.sqrt (oneDateCubicEnergyPrice s (-t) (ENNReal.ofReal K')).toReal
  have hX : 0 ≤ X := Real.sqrt_nonneg _
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  refine ⟨X * (D * (Y * M)), by positivity, ?_⟩
  intro A L hL hL₁ k P hPv hPw C hCv hCw B
  have hB : CubicSymmetric B := pathReset_mask_symmetric A hL b m (m+k)
  obtain ⟨v, hv, hvNorm⟩ := hPacket (m+k) (fun i => w i.val) P hPv hPw
  obtain ⟨u, hu, huNorm⟩ := pathResetPhase_powerGraph B hB w hw (-t)
    (show 0 < s by dsimp only [s]; omega)
    ((hIn A hL hL₁ (m+k)).trans (div_le_self hK' hL₁)) hv
  obtain ⟨y, hy, hyNorm⟩ := hRotate k C hCv hCw hu
  obtain ⟨z, hz, hzNorm⟩ := pathResetPhase_powerGraph B hB w hw t hd
    ((hOut A hL hL₁ (m+k)).trans (div_le_self hK hL₁)) hy
  exact ⟨z, hz, hzNorm.trans (mul_le_mul_of_nonneg_left
    (hyNorm.trans (mul_le_mul_of_nonneg_left
      (huNorm.trans (mul_le_mul_of_nonneg_left hvNorm hY)) hD)) hX)⟩

end QG.Scalar.Laboratory
