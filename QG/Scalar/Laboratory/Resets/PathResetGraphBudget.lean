import QG.Scalar.Laboratory.Resets.ResetJoinedGraphEnergy
import QG.Scalar.Laboratory.Resets.PathResetSandwichColumn
import QG.Scalar.Laboratory.Resets.PathResetFirstEnergy
import QG.Scalar.Laboratory.Resets.ResetHeadEnergy

/-! The exact finite reset price from the original joined graph rows. -/

noncomputable section
open MeasureTheory
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Oscillator Approximation Witness Boson Recognition
open private coordL2 coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber

/-- The trace of the changed head does not depend on the size of the white
prefix containing it. It uses the actual physical Gram in both prefixes. -/
theorem resetEnergy_headTrace {m k : ℕ} (b : WhiteBasis) (hbar : ℝ) :
    (∑ i ∈ Finset.univ.image (Fin.castAdd k : Fin m → Fin (m+k)),
      (cylinderEnergyGram b hbar i i).re) =
      ∑ i : Fin m, (cylinderEnergyGram b hbar i i).re := by
  classical
  rw [Finset.sum_image (fun _ _ _ _ h => Fin.castAdd_injective _ _ h)]
  rfl

/-- Transport the original weighted Gram through a unitary that changes
only a fixed subset of lowering rows on the maximal number graph. -/
theorem resetJoinedGraphEnergy_headChange {n m d : ℕ} (G : Fin n → Fin n → ℂ)
    (A : Fin d → Fin n → ℂ) (hA : ∀ i j, G i j = ∑ k, star (A k i) * A k j)
    (U : Unitary (oscillatorSpace (n+m)) (oscillatorSpace (n+m))) (s : Finset (Fin n))
    (v w : (oscillatorSpace (n+m)).E)
    (hs : ∀ i ∉ s, coordinateGraphLower (Fin.castAdd m i) w =
      U (coordinateGraphLower (Fin.castAdd m i) v)) :
    let d (i : Fin n) := coordinateGraphLower (Fin.castAdd m i) w -
      U (coordinateGraphLower (Fin.castAdd m i) v)
    resetJoinedGraphEnergy G w ≤ 2 * resetJoinedGraphEnergy G v +
      2 * (∑ i ∈ s, (G i i).re) * (∑ i ∈ s, ‖d i‖ ^ 2) := by
  intro d
  let f (x : (oscillatorSpace (n+m)).E) (i : Fin n) := coordinateGraphLower (Fin.castAdd m i) x
  have hd (i : Fin n) (hi : i ∉ s) : d i = 0 := sub_eq_zero.mpr (hs i hi)
  have hw (i : Fin n) : f w i = U (f v i) + d i := (add_sub_cancel (U (f v i)) (f w i)).symm
  exact resetEnergyRows_headChange G A hA U s (f v) (f w) d hd hw

set_option maxHeartbeats 800000 in
/-- The selected physical kernel retains its adjacent symmetries under the
mask demanding at least one index on the fixed head. -/
theorem pathReset_mask_symmetric {c : Constants} {L : ℝ} (S₃ : Shear c)
    (hL : 0 < L) (b : WhiteBasis) (m n : ℕ) :
    CubicSymmetric (fun i a d : Fin n => resetMask (comovingResetCoeff S₃ hL b) m i.val a.val d.val) := by
  constructor
  · intro i j k
    simp only [resetMask, comovingResetCoeff]
    have h : (i.val < m ∨ j.val < m ∨ k.val < m) ↔ (j.val < m ∨ i.val < m ∨ k.val < m) := by tauto
    by_cases hmem : i.val < m ∨ j.val < m ∨ k.val < m
    · rw [ite_eq_left hmem, ite_eq_left (h.mp hmem), S₃.swap₁]
    · rw [ite_eq_right hmem, ite_eq_right (mt h.mpr hmem)]
  · intro i j k
    simp only [resetMask, comovingResetCoeff]
    have h : (i.val < m ∨ j.val < m ∨ k.val < m) ↔ (i.val < m ∨ k.val < m ∨ j.val < m) := by tauto
    by_cases hmem : i.val < m ∨ j.val < m ∨ k.val < m
    · rw [ite_eq_left hmem, ite_eq_left (h.mp hmem), S₃.swap₂]
    · rw [ite_eq_right hmem, ite_eq_right (mt h.mpr hmem)]

/-- The exact finite circuit closes the physical energy budget using the
maximal number graph of the rotated first phase. This form retains the
complete original field spectrum and the same spectator. -/
theorem pathResetSandwichFinite_graphBudget {c : Constants} {l : Layout} {r L : ℝ}
    {H K Y : Hilbert} {n d : ℕ} (S : Sectors H) (b : WhiteBasis)
    (F : Split (oscillatorSpace n) K H)
    (hF : ∀ z : PhaseSpace n, F.left.pull
      (unitaryOp (H := oscillatorSpace n) (weylCoord 1 z.fst z.snd)) =
        unitaryOp (S.displacement (resetPlaneAmplitude b z)))
    (v : K.E) (hv : F.pair (coordinateVacuum n) v = S.vac) (hvNorm : ‖v‖ = 1)
    (J : Split H pathMemory Y)
    (C : Split (oscillatorSpace n) (oscillatorSpace 4) (oscillatorSpace (n+4)))
    (Q : Split (oscillatorSpace (n+4)) K Y)
    (hQ : ∀ a k u, Q.pair (C.pair a u) k = J.pair (F.pair a k) u)
    (hV : C.pair (coordinateVacuum n) (coordinateVacuum 4) = coordinateVacuum (n+4))
    (hW : ∀ (q p : Coord n) (u v : Coord 4),
      C.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
        C.right.pull (unitaryOp (H := oscillatorSpace 4) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (n+4)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (ha : (S.fock c.hbar).energy.nonnegative)
    (he : ∀ i : Fin n, MemLp (energyMode b c.hbar i) 2 (Removal.dm 1))
    (A : Fin d → Fin n → ℂ)
    (hA : ∀ i j, cylinderEnergyGram b c.hbar i j = ∑ k, star (A k i) * A k j)
    (S₃ : Shear c) (hL : 0 < L) (m : ℕ) (t : ℝ) (R : Reset l r c)
    (U : Unitary (oscillatorSpace (n+4)) (oscillatorSpace (n+4)))
    {w : (oscillatorSpace (n+4)).E} {e : ℝ} (he₀ : 0 ≤ e) :
    let B (i a d : Fin n) := resetMask (comovingResetCoeff S₃ hL b) m i.val a.val d.val
    let x := U (C.pair (coordinateCubicPhase B (-t)) (pathPacketVector R))
    let G := cylinderEnergyGram (n := n) b c.hbar
    let mass := (∑ i, ∑ j, G i j *
      ((18 * t ^ 2 * ∑ a : Fin n, ∑ k : Fin n, B i a k * B j a k : ℝ) : ℂ)).re
    Graph (numberOp one_pos (coordinateId (n+4)) 1) x w →
      let y := pathResetSandwichFinite S S₃ hL b m t J (pathLiftRotation Q U)
        (J.pair S.vac (pathPacketVector R)) n
      (ev y (J.left.pull ((S.fock c.hbar).energy.bounded (cost e)))).re ≤
        2 * resetJoinedGraphEnergy G w + 36 * mass * ‖w‖ ^ 2 := by
  intro B x G mass hw y
  have hB : CubicSymmetric B := pathReset_mask_symmetric S₃ hL b m n
  have hx : y = Q.pair (coordinateCubicMultiplier (padCoordinateCubic 4 B) t x) v := by
    have hf : J.pair S.vac (pathPacketVector R) = Q.pair (C.pair (coordinateVacuum n) (pathPacketVector R)) v :=
      (congrArg (fun z => J.pair z (pathPacketVector R)) hv.symm).trans (hQ _ _ _).symm
    change pathResetFieldUnitary J (S.cylinder b (wickCubic_measurable B) t)
      (pathLiftRotation Q U (pathResetFieldUnitary J (S.cylinder b (wickCubic_measurable B) (-t))
        (J.pair S.vac (pathPacketVector R)))) = _
    rw [hf, pathResetFieldUnitary_eq_prefix S b F hF J C Q hQ hV hW B t,
      pathResetFieldUnitary_eq_prefix S b F hF J C Q hQ hV hW B (-t)]
    erw [pathLiftRotation_pair Q (coordinateCubicMultiplier (padCoordinateCubic 4 B) (-t)),
      pathLiftRotation_pair Q U, pathLiftRotation_pair Q (coordinateCubicMultiplier (padCoordinateCubic 4 B) t)]
    have hp := DFunLike.congr_fun (padCoordinateCubic_leftAmplification C hV hW B (-t))
      (C.pair (coordinateVacuum n) (pathPacketVector R))
    erw [C.first] at hp
    change C.pair (coordinateCubicMultiplier B (-t) (coordinateVacuum n)) (pathPacketVector R) =
      coordinateCubicMultiplier (padCoordinateCubic 4 B) (-t) (C.pair (coordinateVacuum n) (pathPacketVector R)) at hp
    erw [coordinateCubicMultiplier_vacuum] at hp
    let V : Unitary (oscillatorSpace (n+4)) (oscillatorSpace (n+4)) :=
      coordinateCubicMultiplier (padCoordinateCubic 4 B) t
    exact congrArg (fun u : (oscillatorSpace (n+4)).E => Q.pair (V (U u)) v) hp.symm
  rw [hx]
  exact resetOrdinary_cubicEnergy_of_graph S b F hF v hv hvNorm J C Q hQ hV hW
    c.quantum.le ha he A hA B hB t hw he₀

end QG.Scalar.Laboratory
