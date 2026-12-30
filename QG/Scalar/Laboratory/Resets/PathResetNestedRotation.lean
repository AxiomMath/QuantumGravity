import QG.Scalar.Laboratory.Resets.ResetOrdinarySpectator
import QG.Scalar.Laboratory.Resets.PathResetJoinedCarrier

/-! A fixed reset and its spectator in every larger white prefix. -/

noncomputable section
namespace QG.Scalar.Laboratory

open ScalarModel Boson Oscillator Approximation Recognition Witness Records

open private joinedPrefixSplit_exists total_of_surjective
  from QG.Scalar.Laboratory.Resets.PathResetJoinedCarrier
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin

/-- Enlarge only the white prefix of the joined rotation. The lifted
operator is the original head operator on the same memory, with the added
oscillators and the retained spectator as identity legs. This holds on the
full carrier and for any fixed head chart and fixed field transport. -/
theorem pathReset_nestedRotation {H K L Y : Hilbert} (S : Sectors H) (b : WhiteBasis)
    {m k : ℕ} (F : Split (oscillatorSpace m) K H)
    (G : Split (oscillatorSpace (m+k)) L H) (v : K.E) (w : L.E)
    (hFv : F.pair (coordinateVacuum m) v = S.vac)
    (hGv : G.pair (coordinateVacuum (m+k)) w = S.vac)
    (hF : ∀ z : PhaseSpace m, F.left.pull
      (unitaryOp (H := oscillatorSpace m) (weylCoord 1 z.fst z.snd)) =
        unitaryOp (S.displacement (resetPlaneAmplitude b z)))
    (hG : ∀ z : PhaseSpace (m+k), G.left.pull
      (unitaryOp (H := oscillatorSpace (m+k)) (weylCoord 1 z.fst z.snd)) =
        unitaryOp (S.displacement (resetPlaneAmplitude b z)))
    (V : Unitary (oscillatorSpace m) (oscillatorSpace m)) (T : Unitary H H)
    (J : Split H pathMemory Y)
    (D : Split (oscillatorSpace m) pathMemory (oscillatorSpace (m+4)))
    (E : Split (oscillatorSpace (m+k)) pathMemory (oscillatorSpace ((m+k)+4)))
    (Q : Split (oscillatorSpace (m+4)) K Y)
    (hQ : ∀ a y p, Q.pair (D.pair a p) y = J.pair (T (F.pair (V.symm a) y)) p) :
    ∃ (I : Hilbert) (C : Split (oscillatorSpace m) (oscillatorSpace k) (oscillatorSpace (m+k)))
      (B : Split (oscillatorSpace k) L I) (W : Unitary K I)
      (P : Split (oscillatorSpace (m+4)) (oscillatorSpace k) (oscillatorSpace ((m+k)+4)))
      (Q' : Split (oscillatorSpace ((m+k)+4)) L Y),
      (∀ a s p, P.pair (D.pair a p) s = E.pair (C.pair (V.symm a) s) p) ∧
      (∀ a y p, Q'.pair (E.pair a p) y = J.pair (T (G.pair a y)) p) ∧
      W v = B.pair (coordinateVacuum k) w ∧
      (∀ z s y, Q.pair z (W.symm (B.pair s y)) = Q'.pair (P.pair z s) y) ∧
      ∀ U : Unitary (oscillatorSpace (m+4)) (oscillatorSpace (m+4)),
        pathLiftRotation Q U = pathLiftRotation Q' (pathLiftRotation P U) := by
  obtain ⟨I,C,B,W,hN,hW,_⟩ := resetOrdinary_nestedFixed S b F G v w hFv hGv hF hG
  obtain ⟨P,hP⟩ := joinedPrefixSplit_exists C E D V
    (LinearIsometryEquiv.refl ℂ (oscillatorSpace (m+k)).E)
  obtain ⟨Q',hQ'⟩ := joinedPrefixSplit_exists G J E
    (LinearIsometryEquiv.refl ℂ (oscillatorSpace (m+k)).E) T
  have hP' (a : (oscillatorSpace m).E) (s : (oscillatorSpace k).E) (p : pathMemory.E) :
      P.pair (D.pair a p) s = E.pair (C.pair (V.symm a) s) p := hP a s p
  have hQ'' (a : (oscillatorSpace (m+k)).E) (y : L.E) (p : pathMemory.E) :
      Q'.pair (E.pair a p) y = J.pair (T (G.pair a y)) p := hQ' a y p
  have hPair (z : (oscillatorSpace (m+4)).E) (s : (oscillatorSpace k).E) (y : L.E) :
      Q.pair z (W.symm (B.pair s y)) = Q'.pair (P.pair z s) y := by
    have he : pairWith Q (W.symm (B.pair s y)) = (pairWith Q' y).comp (pairWith P s) := by
      apply onTotal (pairTotal D)
      rintro ⟨a,p⟩
      change Q.pair (D.pair a p) (W.symm (B.pair s y)) =
        Q'.pair (P.pair (D.pair a p) s) y
      rw [hQ, hN, hP', hQ'']
    exact DFunLike.congr_fun he z
  refine ⟨I,C,B,W,P,Q',hP',hQ'',hW,hPair,fun U => ?_⟩
  have hL : Total (@id L.E) := total_of_surjective (E := L) Function.surjective_id
  apply unitaryOnTotal (pair_total_of_total Q' (pairTotal P) hL)
  rintro ⟨⟨z,s⟩,y⟩
  change pathLiftRotation Q U (Q'.pair (P.pair z s) y) =
    pathLiftRotation Q' (pathLiftRotation P U) (Q'.pair (P.pair z s) y)
  calc
    _ = pathLiftRotation Q U (Q.pair z (W.symm (B.pair s y))) := by rw [hPair]
    _ = Q'.pair (P.pair (U z) s) y := by rw [pathLiftRotation_pair, hPair]
    _ = _ := by rw [pathLiftRotation_pair, pathLiftRotation_pair]

end QG.Scalar.Laboratory
