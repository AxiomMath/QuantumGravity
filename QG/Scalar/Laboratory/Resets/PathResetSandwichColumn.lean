import QG.Scalar.Laboratory.Resets.PathResetSandwich
import QG.Scalar.Laboratory.Resets.PathResetPrefixProfile
import QG.Scalar.Laboratory.Resets.ResetOrdinaryCylinder
import QG.Scalar.Laboratory.Resets.PathResetJoinedCarrier

/-! Exact finite reset cylinder on the original joined prefix. -/

noncomputable section
open MeasureTheory
namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Paths Oscillator Approximation Witness Boson Recognition
open private coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private total_of_surjective from QG.Scalar.Laboratory.Resets.PathResetJoinedCarrier

variable {H K Y : Hilbert} {n : ℕ} (S : Sectors H) (b : WhiteBasis)
  (F : Split (oscillatorSpace n) K H)
  (hF : ∀ z : PhaseSpace n, F.left.pull
    (unitaryOp (H := oscillatorSpace n) (weylCoord 1 z.fst z.snd)) =
      unitaryOp (S.displacement (resetPlaneAmplitude b z)))
  (J : Split H pathMemory Y)
  (C : Split (oscillatorSpace n) (oscillatorSpace 4) (oscillatorSpace (n+4)))
  (Q : Split (oscillatorSpace (n+4)) K Y)
  (hQ : ∀ a k u, Q.pair (C.pair a u) k = J.pair (F.pair a k) u)
  (hV : C.pair (coordinateVacuum n) (coordinateVacuum 4) = coordinateVacuum (n+4))
  (hW : ∀ (q p : Coord n) (u v : Coord 4),
    C.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
      C.right.pull (unitaryOp (H := oscillatorSpace 4) (weylCoord 1 u v)) =
        unitaryOp (H := oscillatorSpace (n+4)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))

include hF hQ hV hW in
/-- The physical cylinder equals the padded ordinary multiplier on the
original carrier, retaining both the stored packet and the spectator. -/
theorem pathResetFieldUnitary_eq_prefix (B : CoordinateCubic n) (t : ℝ) :
    pathResetFieldUnitary J (S.cylinder b (wickCubic_measurable B) t) =
      pathLiftRotation Q (coordinateCubicMultiplier (padCoordinateCubic 4 B) t) := by
  apply unitaryOnTotal (pair_total_of_total Q (pairTotal C)
    (total_of_surjective (E := K) Function.surjective_id))
  rintro ⟨⟨a,u⟩,k⟩
  change pathResetFieldUnitary J (S.cylinder b (wickCubic_measurable B) t)
      (Q.pair (C.pair a u) k) =
    pathLiftRotation Q (coordinateCubicMultiplier (padCoordinateCubic 4 B) t) (Q.pair (C.pair a u) k)
  have h := DFunLike.congr_fun (padCoordinateCubic_leftAmplification C hV hW B t) (C.pair a u)
  rw [C.first] at h
  change C.pair (coordinateCubicMultiplier B t a) u =
    coordinateCubicMultiplier (padCoordinateCubic 4 B) t (C.pair a u) at h
  erw [pathLiftRotation_pair Q (coordinateCubicMultiplier (padCoordinateCubic 4 B) t) (C.pair a u) k, ← h]
  erw [hQ a k u, hQ (coordinateCubicMultiplier B t a) k u]
  erw [pathResetFieldUnitary, QG.Scalar.Integration.splitUnitary_pair,
    resetOrdinary_cylinder S b F hF (wickCubic_measurable B) t]
  rfl

include hF hQ hV hW in
/-- Identify the exact finite two-phase circuit with its Schwartz column on
this prefix when the implemented intermediate unitary preserves Schwartz
representatives. The original field spectator is outside the column. -/
theorem pathResetSandwichFinite_column {c : Constants} {l : Layout} {r L : ℝ}
    (A : Shear c) (hL : 0 < L) (m : ℕ) (t : ℝ) (R : Reset l r c)
    (k : K.E) (hk : F.pair (coordinateVacuum n) k = S.vac)
    (U : Unitary (oscillatorSpace (n+4)) (oscillatorSpace (n+4)))
    (T : SchwartzMap (Coord (n+4)) ℂ → SchwartzMap (Coord (n+4)) ℂ)
    (hT : ∀ f, coordL2 (T f) = U (coordL2 f)) :
    let B (i a d : Fin n) := resetMask (comovingResetCoeff A hL b) m i.val a.val d.val
    let f := pathResetPrefixSchwartz n R
    let target := cubicPhaseSchwartz (padCoordinateCubic 4 B) t
      (T (cubicPhaseSchwartz (padCoordinateCubic 4 B) (-t) f))
    pathResetSandwichFinite S A hL b m t J (pathLiftRotation Q U)
      (J.pair S.vac (pathPacketVector R)) n = Q.pair (coordL2 target) k := by
  intro B f target
  have hf : J.pair S.vac (pathPacketVector R) = Q.pair (coordL2 f) k := by
    erw [← hk, ← hQ (coordinateVacuum n) k (pathPacketVector R)]
    exact congrArg (fun a => Q.pair a k) (pathResetPrefixInput_schwartz R C hV hW)
  change pathResetFieldUnitary J (S.cylinder b (wickCubic_measurable B) t)
    (pathLiftRotation Q U (pathResetFieldUnitary J (S.cylinder b (wickCubic_measurable B) (-t))
      (J.pair S.vac (pathPacketVector R)))) = _
  rw [hf, pathResetFieldUnitary_eq_prefix S b F hF J C Q hQ hV hW B t,
    pathResetFieldUnitary_eq_prefix S b F hF J C Q hQ hV hW B (-t)]
  erw [pathLiftRotation_pair Q (coordinateCubicMultiplier (padCoordinateCubic 4 B) (-t)),
    pathLiftRotation_pair Q U, pathLiftRotation_pair Q (coordinateCubicMultiplier (padCoordinateCubic 4 B) t)]
  have ht : coordL2 target = coordinateCubicMultiplier (padCoordinateCubic 4 B) t
      (U (coordinateCubicMultiplier (padCoordinateCubic 4 B) (-t) (coordL2 f))) := by
    dsimp only [target, coordL2]
    rw [cubicPhaseSchwartz_toLp, show (T (cubicPhaseSchwartz (padCoordinateCubic 4 B) (-t) f)).toLp 2 volume =
      U ((cubicPhaseSchwartz (padCoordinateCubic 4 B) (-t) f).toLp 2 volume) from hT _, cubicPhaseSchwartz_toLp]
  exact congrArg (fun a => Q.pair a k) ht.symm

end QG.Scalar.Laboratory
