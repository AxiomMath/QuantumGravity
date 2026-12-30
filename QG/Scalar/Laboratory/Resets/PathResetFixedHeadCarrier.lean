import QG.Scalar.Laboratory.Resets.ResetSelectedNumberGraph
import QG.Scalar.Laboratory.Resets.PathResetJoinedCarrier

/-! The selected rotation in the original white chart. -/

noncomputable section
namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Witness Recognition
open private total_of_surjective joinedPrefixSplit_exists from QG.Scalar.Laboratory.Resets.PathResetJoinedCarrier
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin

/-- The charted selected rotation, conjugated back to the original white
prefix, acts on exactly the same joint carrier and same spectator. -/
theorem resetSelectedHead_chartChange {n : ℕ} {H K Y : Hilbert}
    (F : Split (oscillatorSpace n) K H) (J : Split H pathMemory Y)
    (C : Split (oscillatorSpace n) (oscillatorSpace 4) (oscillatorSpace (n+4)))
    (V : Unitary (oscillatorSpace n) (oscillatorSpace n))
    (Q Q₀ : Split (oscillatorSpace (n+4)) K Y)
    (hQ : ∀ a k u, Q.pair (C.pair a u) k = J.pair (F.pair (V.symm a) k) u)
    (hQ₀ : ∀ a k u, Q₀.pair (C.pair a u) k = J.pair (F.pair a k) u)
    (i : Fin 4 ↪ Fin n) (θ : Fin 4 → ℝ) :
    pathLiftRotation Q (coordinateUnitary (selectedResetRotation i θ)) =
      pathLiftRotation Q₀ (resetSelectedHead C V i θ) := by
  let A := pathLiftRotation C V
  have h (z : (oscillatorSpace (n+4)).E) (k : K.E) : Q.pair (A z) k = Q₀.pair z k := by
    have hEq : (pairWith Q k).comp (unitaryOp A) = pairWith Q₀ k := by
      apply onTotal (pairTotal C)
      rintro ⟨a,u⟩
      change Q.pair (A (C.pair a u)) k = Q₀.pair (C.pair a u) k
      change Q.pair (pathLiftRotation C V (C.pair a u)) k = _
      rw [pathLiftRotation_pair]
      erw [hQ (V a) k u, V.symm_apply_apply, hQ₀ a k u]
    exact DFunLike.congr_fun hEq z
  let U : Unitary (oscillatorSpace (n+4)) (oscillatorSpace (n+4)) :=
    coordinateUnitary (selectedResetRotation i θ)
  apply unitaryOnTotal (pairTotal Q₀)
  rintro ⟨z,k⟩
  change pathLiftRotation Q U (Q₀.pair z k) = pathLiftRotation Q₀ (resetSelectedHead C V i θ) (Q₀.pair z k)
  calc
    _ = Q.pair (U (A z)) k := by rw [← h z k, pathLiftRotation_pair]
    _ = Q₀.pair (A.symm (U (A z))) k := by rw [← h, A.apply_symm_apply]
    _ = _ := (pathLiftRotation_pair Q₀ (resetSelectedHead C V i θ) z k).symm

end QG.Scalar.Laboratory
