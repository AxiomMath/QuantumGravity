import QG.Scalar.Laboratory.Resets.SelectedResetFactor

/-! The selected rotation in the same product presentation used by the
physical reset, with the inactive field coordinates kept as spectators. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Recognition Witness Records
open private selectResetCoordinates from QG.Scalar.Laboratory.Resets.SelectedResetRotation
open private coordinateAction from QG.Scalar.Laboratory.Paths.PathMemoryComplete
open private coordinateVacuum_spec pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin

variable {n : ℕ}

private theorem coordinateSplit_coherent {a b d : ℕ}
    (D : Split (oscillatorSpace a) (oscillatorSpace b) (oscillatorSpace d))
    (f : Coord a → Coord b → Coord d)
    (hv : D.pair (coordinateVacuum a) (coordinateVacuum b) = coordinateVacuum d)
    (hW : ∀ (q p : Coord a) (u v : Coord b),
      D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
        unitaryOp (weylCoord 1 (f q u) (f p v)))
    (q p : Coord a) (u v : Coord b) :
    D.pair (weylCoord 1 q p (coordinateVacuum a)) (weylCoord 1 u v (coordinateVacuum b)) =
      weylCoord 1 (f q u) (f p v) (coordinateVacuum d) := by
  have h := DFunLike.congr_fun (hW q p u v)
    (D.pair (coordinateVacuum a) (coordinateVacuum b))
  rw [mul_apply_eq_comp, D.second, D.first] at h
  exact h.trans (congrArg (weylCoord 1 (f q u) (f p v)) hv)

private abbrev Mem := oscillatorSpace 4
private abbrev Double := oscillatorSpace (4+4)

/-- For any ordinary Gaussian split of the field prefix and a fresh
packet, the selected rotation agrees with the existing double-memory
rotation in a field split carrying the selected four modes. All tensor
identifications hold on the entire Hilbert carriers. -/
theorem selectedReset_joined (i : Fin 4 ↪ Fin n)
    (C : Split (oscillatorSpace n) Mem (oscillatorSpace (n+4)))
    (hC : C.pair (coordinateVacuum n) (coordinateVacuum 4) = coordinateVacuum (n+4))
    (hCW : ∀ (q p : Coord n) (u v : Coord 4),
      C.left.pull (unitaryOp (weylCoord 1 q p)) * C.right.pull (unitaryOp (weylCoord 1 u v)) =
        unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (D : Split Mem Mem Double)
    (hD : D.pair (coordinateVacuum 4) (coordinateVacuum 4) = coordinateVacuum (4+4))
    (hDW : ∀ q p u v : Coord 4,
      D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
        unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v))) :
    ∃ A : Split Mem (oscillatorSpace (n-4)) (oscillatorSpace n),
      A.pair (coordinateVacuum 4) (coordinateVacuum (n-4)) = coordinateVacuum n ∧
      (∀ (q p : Coord 4) (u v : Coord (n-4)),
        let E := selectFieldCoordinates i
        A.left.pull (unitaryOp (weylCoord 1 q p)) * A.right.pull (unitaryOp (weylCoord 1 u v)) =
          unitaryOp (weylCoord 1 (E (joinCoord q u)) (E (joinCoord p v)))) ∧
      ∀ θ, coordinateUnitary (selectedResetRotation i θ) =
        pathLiftRotation (pathRebracket A C D) (coordinateUnitary (resetCoordinateRotation θ)) := by
  obtain ⟨A, hA, hAW⟩ := selectedFieldFactor_exists i
  obtain ⟨B, hB, hRot, hBW⟩ := selectedResetFactor_exists i
  let R := pathRebracket A C D
  let gf (z : PhaseSpace 4) : Mem.E := (coordinateAction 4).W z (coordinateVacuum 4)
  let gs (z : PhaseSpace (n-4)) : (oscillatorSpace (n-4)).E :=
    (coordinateAction (n-4)).W z (coordinateVacuum (n-4))
  have hf : Total gf := (coordinateVacuum_spec 4).2
  have hs : Total gs := (coordinateVacuum_spec (n-4)).2
  have hCoherent (z w : PhaseSpace 4) (r : PhaseSpace (n-4)) :
      B.pair (D.pair (gf z) (gf w)) (gs r) =
        C.pair (A.pair (gf z) (gs r)) (gf w) := by
    have eD := coordinateSplit_coherent D joinCoord hD hDW z.fst z.snd w.fst w.snd
    have eA := coordinateSplit_coherent A
      (fun q u => selectFieldCoordinates i (joinCoord q u)) hA hAW z.fst z.snd r.fst r.snd
    have eB := coordinateSplit_coherent B
      (fun q u => selectResetCoordinates i (joinCoord q u)) hB hBW
      (joinCoord z.fst w.fst) (joinCoord z.snd w.snd) r.fst r.snd
    have eC := coordinateSplit_coherent C joinCoord hC hCW
      (selectFieldCoordinates i (joinCoord z.fst r.fst))
      (selectFieldCoordinates i (joinCoord z.snd r.snd)) w.fst w.snd
    change D.pair (gf z) (gf w) = _ at eD
    change A.pair (gf z) (gs r) = _ at eA
    rw [eD, eA]
    exact eB.trans ((congrArg₂ (fun q p => weylCoord 1 q p (coordinateVacuum (n+4)))
      (selectResetCoordinates_join i z.fst w.fst r.fst)
      (selectResetCoordinates_join i z.snd w.snd r.snd)).trans eC.symm)
  have hPart (r : PhaseSpace (n-4)) (v : Double.E) : B.pair v (gs r) = R.pair v (gs r) := by
    have h : pairWith B (gs r) = pairWith R (gs r) := by
      apply onTotal (pair_total_of_total D hf hf)
      rintro ⟨z,w⟩
      change B.pair (D.pair (gf z) (gf w)) (gs r) =
        R.pair (D.pair (gf z) (gf w)) (gs r)
      exact (hCoherent z w r).trans (pathRebracket_pair A C D (gf z) (gs r) (gf w)).symm
    exact DFunLike.congr_fun h v
  have hPair (v : Double.E) (s : (oscillatorSpace (n-4)).E) : B.pair v s = R.pair v s := by
    have h : pairWith (swapLegs B) v = pairWith (swapLegs R) v := by
      apply onTotal hs
      intro r
      exact hPart r v
    exact DFunLike.congr_fun h s
  refine ⟨A, hA, hAW, fun θ => ?_⟩
  apply unitaryOnTotal (pairTotal R)
  rintro ⟨a,s⟩
  let U : Unitary (oscillatorSpace (n+4)) (oscillatorSpace (n+4)) :=
    coordinateUnitary (selectedResetRotation i θ)
  let V : Unitary Double Double := coordinateUnitary (resetCoordinateRotation θ)
  change U (R.pair a s) = pathLiftRotation R V (R.pair a s)
  calc
    U (R.pair a s) = U (B.pair a s) := congrArg U (hPair a s).symm
    _ = B.pair (V a) s := hRot θ a s
    _ = R.pair (V a) s := hPair (V a) s
    _ = _ := (pathLiftRotation_pair R V a s).symm

end QG.Scalar.Laboratory
