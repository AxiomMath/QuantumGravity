import QG.Scalar.Laboratory.Resets.PathResetEnergyPropagation

/-! Uniform physical energy of the finite sandwich with fixed changed field rows. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Oscillator Approximation Witness Boson Recognition
open private normalizedLower from QG.Scalar.Laboratory.Resets.CoordinateLowerSector
open private coordinateId coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- At a finite prefix the actual two-sided reset has a bounded cut mean.
The norm and kernel bounds used here can be chosen uniformly in the prefix
and angle. Only the trace on the fixed head enters the rotation cost. -/
theorem pathResetSandwichFinite_fixedHeadEnergy {c : Constants} {l : Layout} {r L : ℝ}
    {H K Y : Hilbert} {m k : ℕ} (S : Sectors H) (b : WhiteBasis)
    (F : Split (oscillatorSpace (m+k)) K H)
    (hF : ∀ z : PhaseSpace (m+k), F.left.pull
      (unitaryOp (H := oscillatorSpace (m+k)) (weylCoord 1 z.fst z.snd)) =
        unitaryOp (S.displacement (resetPlaneAmplitude b z)))
    (v : K.E) (hv : F.pair (coordinateVacuum (m+k)) v = S.vac) (hvNorm : ‖v‖ = 1)
    (J : Split H pathMemory Y)
    (C : Split (oscillatorSpace (m+k)) (oscillatorSpace 4) (oscillatorSpace (m+k+4)))
    (Q : Split (oscillatorSpace (m+k+4)) K Y)
    (hQ : ∀ a y u, Q.pair (C.pair a u) y = J.pair (F.pair a y) u)
    (hV : C.pair (coordinateVacuum (m+k)) (coordinateVacuum 4) = coordinateVacuum (m+k+4))
    (hW : ∀ (q p : Coord (m+k)) (u v : Coord 4),
      C.left.pull (unitaryOp (H := oscillatorSpace (m+k)) (weylCoord 1 q p)) *
        C.right.pull (unitaryOp (H := oscillatorSpace 4) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (m+k+4)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (ha : (S.fock c.hbar).energy.nonnegative)
    (he : ∀ i : Fin (m+k), b i.val ∈ whiteWeightedDomain (whiteGraphWeight c.hbar))
    (A : Shear c) (hL : 0 < L) (t : ℝ) (R : Reset l r c) (p : Osc 4)
    (hp : Graph (numberOp one_pos (coordinateId 4) 1) (pathPacketVector R) p)
    (U : Unitary (oscillatorSpace (m+k+4)) (oscillatorSpace (m+k+4)))
    {D : ℝ} (hD : 0 ≤ D)
    (hU : ∀ {x w}, Graph (numberOp one_pos (coordinateId (m+k+4)) 1) x w →
      ∃ z, Graph (numberOp one_pos (coordinateId (m+k+4)) 1) (U x) z ∧ ‖z‖ ≤ D * ‖w‖ ∧
        ∀ i : Fin k, coordinateGraphLower (Fin.castAdd 4 (Fin.natAdd m i)) z =
          U (coordinateGraphLower (Fin.castAdd 4 (Fin.natAdd m i)) w))
    {M N : ℝ} (hM : 0 ≤ M) {e : ℝ} (he₀ : 0 ≤ e) :
    let B (i a d : Fin (m+k)) := resetMask (comovingResetCoeff A hL b) m i.val a.val d.val
    let G := cylinderEnergyGram (n := m+k) b c.hbar
    let mass := (∑ i, ∑ j, G i j *
      ((18 * t ^ 2 * ∑ a : Fin (m+k), ∑ d : Fin (m+k), B i a d * B j a d : ℝ) : ℂ)).re
    let trace := ∑ i : Fin m, (cylinderEnergyGram b c.hbar i i).re
    mass ≤ M →
    1 + 36 * |t| * Real.sqrt (cubicCoefficientSq B) + 972 * t ^ 2 * cubicCoefficientSq B +
      ‖p - pathPacketVector R‖ ≤ N →
    let z := pathResetSandwichFinite S A hL b m t J (pathLiftRotation Q U)
      (J.pair S.vac (pathPacketVector R)) (m+k)
    (ev z (J.left.pull ((S.fock c.hbar).energy.bounded (cost e)))).re ≤
      144 * M * ‖p‖ ^ 2 + 4 * trace * ((m : ℝ) * ((D+1) * N) ^ 2) +
        36 * M * (D * N) ^ 2 := by
  intro B G mass trace hMass hNum z
  have hh := c.quantum.le
  obtain ⟨d, W, hWGram⟩ := cylinderEnergyGram_factor b hh he
  have hB : CubicSymmetric B := pathReset_mask_symmetric A hL b m (m+k)
  let f := cubicPhaseSchwartz (padCoordinateCubic 4 B) (-t) (pathResetPrefixSchwartz (m+k) R)
  obtain ⟨w, hw, hwBound⟩ := pathResetFirstPhase_numberBound C hV hW R B hB (-t) hp
  have hN : ‖w‖ ≤ N := hwBound.trans (by simpa only [abs_neg, neg_sq] using hNum)
  have hTrace : 0 ≤ trace := by
    apply Finset.sum_nonneg
    intro i _
    rw [cylinderEnergyGram_eq_whiteEnergy b hh i i (he (Fin.castAdd k i)) (he (Fin.castAdd k i))]
    let u := whiteEnergyMap c.hbar ⟨b i.val, he (Fin.castAdd k i)⟩
    exact (sq_nonneg ‖u‖).trans_eq (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u)
  have hFirst := pathResetFirstPhase_energyBound C hV hW R G W hWGram B hB (-t) hp
  have hFirst' : resetJoinedGraphEnergy G w ≤ 36 * M * ‖p‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMass (by norm_num : (0 : ℝ) ≤ 36))
      (sq_nonneg ‖p‖)
    refine le_trans ?_ h
    unfold resetJoinedGraphEnergy
    simp_rw [coordinateGraphLower_eq_schwartz _ f hw]
    simpa only [f, mass, neg_sq] using hFirst
  obtain ⟨a, haGraph, haNorm, haTail⟩ := hU hw
  have haNorm' : ‖a‖ ≤ D * N := haNorm.trans (mul_le_mul_of_nonneg_left hN hD)
  have hSum : ‖a‖ + ‖w‖ ≤ (D+1) * N := by
    rw [add_mul, one_mul]
    exact add_le_add haNorm' hN
  have hRot := resetJoinedGraphEnergy_of_unchangedTail b hh he W hWGram U w a haTail
  have hRot' : resetJoinedGraphEnergy G a ≤ 2 * (36 * M * ‖p‖ ^ 2) +
      2 * trace * ((m : ℝ) * ((D+1) * N) ^ 2) := by
    apply hRot.trans
    exact add_le_add (mul_le_mul_of_nonneg_left hFirst' (by norm_num))
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hSum 2) (by positivity))
        (by positivity))
  have haGraph' := haGraph
  erw [pathResetFirstPhase_column C hV hW R B (-t)] at haGraph'
  have hLast := pathResetSandwichFinite_graphBudget S b F hF v hv hvNorm J C Q hQ hV hW ha
    (fun i => energyMode_memLp_of_whiteGraph hh b i (he i)) W hWGram A hL m t R U he₀ haGraph'
  change (ev z (J.left.pull ((S.fock c.hbar).energy.bounded (cost e)))).re ≤ _
  refine hLast.trans ?_
  have hMassSq : 36 * mass * ‖a‖ ^ 2 ≤ 36 * M * (D * N) ^ 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMass (by norm_num)) (sq_nonneg ‖a‖)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) haNorm' 2) (by positivity))
  calc
    _ ≤ 2 * (2 * (36 * M * ‖p‖ ^ 2) + 2 * trace * ((m : ℝ) * ((D+1) * N) ^ 2)) +
      36 * M * (D * N) ^ 2 := add_le_add (mul_le_mul_of_nonneg_left hRot' (by norm_num)) hMassSq
    _ = _ := by ring

end QG.Scalar.Laboratory
