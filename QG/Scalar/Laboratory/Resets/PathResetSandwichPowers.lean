import QG.Scalar.Laboratory.Resets.PathResetPowerColumn
import QG.Scalar.Laboratory.Resets.PathResetCylinderRead

/-! Joint moment reads of the exact finite two-phase reset on the original carrier. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Boson Boson.Removal Oscillator Approximation Witness Recognition
open private sectionPower from QG.Scalar.Laboratory.Resets.PathResetPhasePowers
open private cylinderVacuumEmbedding from QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding

variable {c : Constants} {l : Layout} {r L : ℝ} {H K Y : Hilbert} {n : ℕ}

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each capped physical joint moment is controlled by the full additive
occupation graph on the very same prefix. The memory and the unobserved
vacuum factor are both retained. -/
theorem pathResetSandwichFinite_powerRead (S : Sectors H) (b : WhiteBasis)
    (F : Split (oscillatorSpace n) K H)
    (hF : ∀ z : PhaseSpace n, F.left.pull
      (unitaryOp (H := oscillatorSpace n) (weylCoord 1 z.fst z.snd)) =
        unitaryOp (S.displacement (resetPlaneAmplitude b z)))
    (v : K.E) (hv : F.pair (coordinateVacuum n) v = S.vac)
    (J : Split H pathMemory Y)
    (P : Split (oscillatorSpace n) pathMemory (oscillatorSpace (n+4)))
    (Q : Split (oscillatorSpace (n+4)) K Y)
    (hQ : ∀ a k u, Q.pair (P.pair a u) k = J.pair (F.pair a k) u)
    (hV : P.pair (coordinateVacuum n) (coordinateVacuum 4) = coordinateVacuum (n+4))
    (hW : ∀ (q p : Coord n) (u v : Coord 4),
      P.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
        P.right.pull (unitaryOp (H := pathMemory) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (n+4)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (R : Reset l r c) (A : Shear c) (hL : 0 < L) (m : ℕ) (t : ℝ)
    (U : Unitary (oscillatorSpace (n+4)) (oscillatorSpace (n+4)))
    (w : ℕ → ℝ) (hw : ∀ i, 1 ≤ w i) (d : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hSynthesis : ∀ z : Fin n → ℂ,
      (∫⁻ p : Modes 1, ENNReal.ofReal (((1 + c.hbar * ‖p.1 0‖)^d)^2) *
        ENNReal.ofReal (‖∑ i : Fin n, modeProd (configuration (b i.val)) p * z i‖^2) ∂dm 1) ≤
        ENNReal.ofReal C * ∑ i, ENNReal.ofReal ((w i.val^d)^2) * ENNReal.ofReal (‖z i‖^2))
    {y : (oscillatorSpace (n+4)).E} :
    let B (i j k : Fin n) := resetMask (comovingResetCoeff A hL b) m i.val j.val k.val
    Graph (sectionPower w n (2*d+1)) (pathResetPowerColumn R B t P U) y →
    ∀ k : ℕ,
      let z := pathResetSandwichFinite S A hL b m t J (pathLiftRotation Q U)
        (J.pair S.vac (pathPacketVector R)) n
      let E := S.jointEnergy c.hbar 1
      (ev z (J.left.pull (E.bounded (Recognition.cost (k : ℝ) ∘
        fun a => (1 + max a 0) ^ (2 * (d : ℝ)))))).re ≤ (1+C) * ‖y‖^2 := by
  intro B hy k z E
  let u := pathResetPowerColumn R B t P U
  have hz : z = Q.pair u v := by
    have hf : J.pair S.vac (pathPacketVector R) =
        Q.pair (P.pair (coordinateVacuum n) (pathPacketVector R)) v :=
      (congrArg (fun z => J.pair z (pathPacketVector R)) hv.symm).trans (hQ _ _ _).symm
    change pathResetFieldUnitary J (S.cylinder b (wickCubic_measurable B) t)
      (pathLiftRotation Q U (pathResetFieldUnitary J (S.cylinder b (wickCubic_measurable B) (-t))
        (J.pair S.vac (pathPacketVector R)))) = _
    rw [hf, pathResetFieldUnitary_eq_prefix S b F hF J P Q hQ hV hW B t,
      pathResetFieldUnitary_eq_prefix S b F hF J P Q hQ hV hW B (-t)]
    erw [pathLiftRotation_pair Q (coordinateCubicMultiplier (padCoordinateCubic 4 B) (-t)),
      pathLiftRotation_pair Q U, pathLiftRotation_pair Q (coordinateCubicMultiplier (padCoordinateCubic 4 B) t)]
    rfl
  let V := cylinderVacuumEmbedding S b n
  let T := E.bounded (Recognition.cost (k : ℝ) ∘ fun a => (1 + max a 0) ^ (2 * (d : ℝ)))
  let W := fun i : Fin n => w i.val
  have hW₁ (i : Fin n) : 1 ≤ W i := hw i.val
  rw [hz, pathResetJoined_cylinderRead_eq S b F hF v hv J P Q hQ T u]
  refine pathWeightedNumberPower_left_read P hV hW (2*d+1) W hW₁ _
    (show 0 ≤ 1+C by positivity) ?_ hy
  intro a z' ha
  change (⟪a, V.toContinuousLinearMap.adjoint (T (V a))⟫_ℂ).re ≤ _
  refine le_trans (le_of_eq (congrArg Complex.re
    (ContinuousLinearMap.adjoint_inner_right V.toContinuousLinearMap a (T (V a))))) ?_
  exact pathReset_cylinderCappedRead_le_additivePower S d b W c.quantum hC hSynthesis hW₁ ha k

end QG.Scalar.Laboratory
