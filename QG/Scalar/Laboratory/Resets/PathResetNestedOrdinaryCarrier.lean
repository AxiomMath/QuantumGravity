import QG.Scalar.Laboratory.Resets.PathResetNestedRotation
import QG.Scalar.Laboratory.Resets.ResetMemoryReindex

/-! The fixed reset on the original ordinary large prefix and its spectator. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson Oscillator Approximation Recognition Witness Records

open private joinedPrefixSplit_exists total_of_surjective from QG.Scalar.Laboratory.Resets.PathResetJoinedCarrier
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin

/-- Enlarge an already chosen ordinary field head while keeping its
four memory modes, its rotation, and the actual spectator of the larger
prefix. The unitary on the larger ordinary prefix is given by exactly
the memory permutation, the fixed head amplification, and its inverse. -/
theorem pathReset_nestedOrdinaryCarrier {H K L Y : Hilbert} (S : Sectors H) (b : WhiteBasis)
    {m k : ℕ} (F : Split (oscillatorSpace m) K H)
    (G : Split (oscillatorSpace (m + k)) L H) (v : K.E) (w : L.E)
    (hFv : F.pair (coordinateVacuum m) v = S.vac)
    (hGv : G.pair (coordinateVacuum (m + k)) w = S.vac)
    (hF : ∀ z : PhaseSpace m, F.left.pull
      (unitaryOp (H := oscillatorSpace m) (weylCoord 1 z.fst z.snd)) =
        unitaryOp (S.displacement (resetPlaneAmplitude b z)))
    (hG : ∀ z : PhaseSpace (m + k), G.left.pull
      (unitaryOp (H := oscillatorSpace (m + k)) (weylCoord 1 z.fst z.snd)) =
        unitaryOp (S.displacement (resetPlaneAmplitude b z)))
    (J : Split H pathMemory Y)
    (D : Split (oscillatorSpace m) pathMemory (oscillatorSpace (m + 4)))
    (hDv : D.pair (coordinateVacuum m) (coordinateVacuum 4) = coordinateVacuum (m + 4))
    (hDw : ∀ (q p : Coord m) (u v : Coord 4),
      D.left.pull (unitaryOp (H := oscillatorSpace m) (weylCoord 1 q p)) *
        D.right.pull (unitaryOp (H := oscillatorSpace 4) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (m + 4)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (P : Split (oscillatorSpace (m + k)) pathMemory (oscillatorSpace (m + k + 4)))
    (hPv : P.pair (coordinateVacuum (m + k)) (coordinateVacuum 4) = coordinateVacuum (m + k + 4))
    (hPw : ∀ (q p : Coord (m + k)) (u v : Coord 4),
      P.left.pull (unitaryOp (H := oscillatorSpace (m + k)) (weylCoord 1 q p)) *
        P.right.pull (unitaryOp (H := oscillatorSpace 4) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (m + k + 4)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (C : Split (oscillatorSpace (m + 4)) (oscillatorSpace k) (oscillatorSpace (m + 4 + k)))
    (hCv : C.pair (coordinateVacuum (m + 4)) (coordinateVacuum k) = coordinateVacuum (m + 4 + k))
    (hCw : ∀ (q p : Coord (m + 4)) (u v : Coord k),
      C.left.pull (unitaryOp (H := oscillatorSpace (m + 4)) (weylCoord 1 q p)) *
        C.right.pull (unitaryOp (H := oscillatorSpace k) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (m + 4 + k)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (Q : Split (oscillatorSpace (m + 4)) K Y)
    (hQ : ∀ a y u, Q.pair (D.pair a u) y = J.pair (F.pair a y) u) :
    ∃ (I : Hilbert) (A : Split (oscillatorSpace m) (oscillatorSpace k) (oscillatorSpace (m + k)))
      (B : Split (oscillatorSpace k) L I) (W : Unitary K I)
      (Q' : Split (oscillatorSpace (m + k + 4)) L Y),
      (∀ a s y, F.pair a (W.symm (B.pair s y)) = G.pair (A.pair a s) y) ∧
      W v = B.pair (coordinateVacuum k) w ∧
      (∀ a y u, Q'.pair (P.pair a u) y = J.pair (G.pair a y) u) ∧
      (∀ z s y, Q.pair z (W.symm (B.pair s y)) =
        Q'.pair ((resetMemoryReindex m k).symm (C.pair z s)) y) ∧
      ∀ U : Unitary (oscillatorSpace (m + 4)) (oscillatorSpace (m + 4)),
        pathLiftRotation Q U = pathLiftRotation Q'
          (((resetMemoryReindex m k).trans (pathLiftRotation C U)).trans (resetMemoryReindex m k).symm) := by
  obtain ⟨I, A, B, W, hNested, hVac, hAw⟩ := resetOrdinary_nestedFixed S b F G v w hFv hGv hF hG
  have hw : w ≠ 0 := by
    intro hw0
    have he := congrArg norm hGv
    rw [pairNorm, hw0, norm_zero, mul_zero, S.vac_norm] at he
    exact zero_ne_one he
  have hAv : A.pair (coordinateVacuum m) (coordinateVacuum k) = coordinateVacuum (m + k) := by
    have he := hNested (coordinateVacuum m) (coordinateVacuum k) w
    rw [← hVac, W.symm_apply_apply, hFv, ← hGv] at he
    have hsub : G.pair (A.pair (coordinateVacuum m) (coordinateVacuum k) - coordinateVacuum (m + k)) w = 0 := by
      change pairWith G w (A.pair (coordinateVacuum m) (coordinateVacuum k) - coordinateVacuum (m + k)) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr he.symm
    have hn := congrArg norm hsub
    rw [pairNorm, norm_zero] at hn
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hn).resolve_right (norm_ne_zero_iff.mpr hw)))
  let R := resetMemoryReindex m k
  have hPerm := resetMemoryReindex_pair A P D C (joinedHermite_pair A hAv hAw)
    (joinedHermite_pair P hPv hPw) (joinedHermite_pair D hDv hDw) (joinedHermite_pair C hCv hCw)
  obtain ⟨Q', hQ'⟩ := joinedPrefixSplit_exists G J P (LinearIsometryEquiv.refl ℂ (oscillatorSpace (m + k)).E)
    (LinearIsometryEquiv.refl ℂ H.E)
  have hQlarge (a : (oscillatorSpace (m + k)).E) (y : L.E) (u : pathMemory.E) :
      Q'.pair (P.pair a u) y = J.pair (G.pair a y) u := hQ' a y u
  have hPair (z : (oscillatorSpace (m + 4)).E) (s : (oscillatorSpace k).E) (y : L.E) :
      Q.pair z (W.symm (B.pair s y)) = Q'.pair (R.symm (C.pair z s)) y := by
    have he : pairWith Q (W.symm (B.pair s y)) =
        (pairWith Q' y).comp (R.symm.toLinearIsometry.toContinuousLinearMap.comp (pairWith C s)) := by
      apply onTotal (pairTotal D)
      rintro ⟨a,u⟩
      change Q.pair (D.pair a u) (W.symm (B.pair s y)) = Q'.pair (R.symm (C.pair (D.pair a u) s)) y
      have hp : R (P.pair (A.pair a s) u) = C.pair (D.pair a u) s := hPerm a s u
      rw [← hp, R.symm_apply_apply, hQlarge, hQ, hNested]
    exact DFunLike.congr_fun he z
  refine ⟨I, A, B, W, Q', hNested, hVac, hQlarge, hPair, fun U => ?_⟩
  let P' := transportSplit C R
  let U' := (R.trans (pathLiftRotation C U)).trans R.symm
  have hL : Total (@id L.E) := total_of_surjective (E := L) Function.surjective_id
  apply unitaryOnTotal (pair_total_of_total Q' (pairTotal P') hL)
  rintro ⟨⟨z,s⟩,y⟩
  change pathLiftRotation Q U (Q'.pair (R.symm (C.pair z s)) y) =
    pathLiftRotation Q' U' (Q'.pair (R.symm (C.pair z s)) y)
  calc
    _ = pathLiftRotation Q U (Q.pair z (W.symm (B.pair s y))) := by rw [hPair]
    _ = Q'.pair (R.symm (C.pair (U z) s)) y := by rw [pathLiftRotation_pair, hPair]
    _ = _ := by
      rw [pathLiftRotation_pair]
      change Q'.pair (R.symm (C.pair (U z) s)) y =
        Q'.pair (R.symm (pathLiftRotation C U (R (R.symm (C.pair z s))))) y
      rw [R.apply_symm_apply, pathLiftRotation_pair]

end QG.Scalar.Laboratory
