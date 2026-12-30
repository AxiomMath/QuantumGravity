import QG.Scalar.Laboratory.Resets.ResetCoordinateReindex

/-! Identify the selected coordinate rotation with the original
eight-coordinate oscillator rotation and an untouched spectator. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Recognition Witness Records
open private selectResetCoordinates from QG.Scalar.Laboratory.Resets.SelectedResetRotation

variable {n : ℕ}

private theorem selectedResetFactor_rotation (i : Fin 4 ↪ Fin n) (θ : Fin 4 → ℝ)
    (v : Osc ((4+4)+(n-4))) :
    let E := selectResetCoordinates i
    let T := reindexCoordinateUnitary E
    coordinateUnitary (selectedResetRotation i θ) (T.symm v) =
      T.symm (coordinateUnitary (blockCoordinate (n-4) (resetCoordinateRotation θ)) v) := by
  let E := selectResetCoordinates i
  let B := blockCoordinate (n-4) (resetCoordinateRotation θ)
  let T := reindexCoordinateUnitary E
  change coordinateUnitary (E.symm.trans (B.trans E)) (T.symm v) =
    T.symm (coordinateUnitary B v)
  rw [← reindexCoordinateUnitary_same, reindexCoordinateUnitary_trans,
    reindexCoordinateUnitary_trans, reindexCoordinateUnitary_same,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply]
  change reindexCoordinateUnitary E.symm (coordinateUnitary B (T (T.symm v))) = _
  rw [T.apply_symm_apply, ← reindexCoordinateUnitary_symm]

open private transported_apply from QG.Scalar.BlackHoles.Records.Memory.Tensor

private theorem reindexedSplit_weyl {a b d : ℕ} (E : Coord (a+b) ≃ₗᵢ[ℝ] Coord d)
    (D : Split (oscillatorSpace a) (oscillatorSpace b) (oscillatorSpace (a+b)))
    (hW : ∀ (q p : Coord a) (u v : Coord b),
      D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
        unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (q p : Coord a) (u v : Coord b) :
    let T : Unitary (oscillatorSpace d) (oscillatorSpace (a+b)) :=
      reindexCoordinateUnitary E
    let D' := transportSplit D T
    D'.left.pull (unitaryOp (weylCoord 1 q p)) * D'.right.pull (unitaryOp (weylCoord 1 u v)) =
      unitaryOp (weylCoord 1 (E (joinCoord q u)) (E (joinCoord p v))) := by
  let T : Unitary (oscillatorSpace d) (oscillatorSpace (a+b)) :=
    reindexCoordinateUnitary E
  let D' := transportSplit D T
  let A : Op (oscillatorSpace a) := unitaryOp (weylCoord 1 q p)
  let C : Op (oscillatorSpace b) := unitaryOp (weylCoord 1 u v)
  change D'.left.pull A * D'.right.pull C = _
  apply ContinuousLinearMap.ext
  intro x
  have h : (D'.left.pull A * D'.right.pull C) x =
      T.symm ((D.left.pull A * D.right.pull C) (T x)) := by
    rw [mul_apply_eq_comp, mul_apply_eq_comp]
    change (postChannel (inclusionChannel T.toLinearIsometry) D.left).pull A
      ((postChannel (inclusionChannel T.toLinearIsometry) D.right).pull C x) = _
    rw [transported_apply, transported_apply, T.apply_symm_apply]
  rw [h]
  have hw := DFunLike.congr_fun (hW q p u v) (T x)
  change (D.left.pull A * D.right.pull C) (T x) = _ at hw
  rw [hw]
  let z : Osc d := x
  change (reindexCoordinateUnitary E).symm
      (weylCoord 1 (joinCoord q u) (joinCoord p v) (reindexCoordinateUnitary E z)) =
        weylCoord 1 (E (joinCoord q u)) (E (joinCoord p v)) z
  rw [reindexCoordinateUnitary_symm, reindexCoordinateUnitary_apply_weyl,
    ← reindexCoordinateUnitary_symm, E.symm_symm, LinearIsometryEquiv.symm_apply_apply]

private theorem reindexedSplit_vacuum {a b d : ℕ} (E : Coord (a+b) ≃ₗᵢ[ℝ] Coord d)
    (D : Split (oscillatorSpace a) (oscillatorSpace b) (oscillatorSpace (a+b)))
    (hVac : D.pair (coordinateVacuum a) (coordinateVacuum b) = coordinateVacuum (a+b)) :
    let T : Unitary (oscillatorSpace d) (oscillatorSpace (a+b)) :=
      reindexCoordinateUnitary E
    (transportSplit D T).pair (coordinateVacuum a) (coordinateVacuum b) = coordinateVacuum d := by
  let T : Unitary (oscillatorSpace d) (oscillatorSpace (a+b)) :=
    reindexCoordinateUnitary E
  change (T.symm (D.pair (coordinateVacuum a) (coordinateVacuum b)) : Osc d) = coordinateVacuum d
  rw [hVac]
  change (reindexCoordinateUnitary E).symm (coordinateVacuum (a+b)) = _
  rw [reindexCoordinateUnitary_symm, reindexCoordinateUnitary_vacuum]

/-- The selected four coordinates form the field oscillator factor,
with the complementary prefix and its ordinary Weyls still present. -/
theorem selectedFieldFactor_exists (i : Fin 4 ↪ Fin n) :
    ∃ A : Split (oscillatorSpace 4) (oscillatorSpace (n-4)) (oscillatorSpace n),
      A.pair (coordinateVacuum 4) (coordinateVacuum (n-4)) = coordinateVacuum n ∧
      ∀ (q p : Coord 4) (u v : Coord (n-4)),
        let E := selectFieldCoordinates i
        A.left.pull (unitaryOp (weylCoord 1 q p)) * A.right.pull (unitaryOp (weylCoord 1 u v)) =
          unitaryOp (weylCoord 1 (E (joinCoord q u)) (E (joinCoord p v))) := by
  obtain ⟨D, hVac, hW⟩ := joinWeyl_split_dims 4 (n-4)
  let E := selectFieldCoordinates i
  let T : Unitary (oscillatorSpace n) (oscillatorSpace (4+(n-4))) :=
    reindexCoordinateUnitary E
  exact ⟨transportSplit D T, reindexedSplit_vacuum E D hVac, reindexedSplit_weyl E D hW⟩

/-- The rotation on the selected coordinates is the actual eight-coordinate
unitary on a split of the full finite oscillator. The remaining number
of coordinates is kept exactly, including the case of zero spectator
coordinates. The split carries the ordinary product vacuum. -/
theorem selectedResetFactor_exists (i : Fin 4 ↪ Fin n) :
    ∃ D : Split (oscillatorSpace (4+4)) (oscillatorSpace (n-4)) (oscillatorSpace (n+4)),
      D.pair (coordinateVacuum (4+4)) (coordinateVacuum (n-4)) = coordinateVacuum (n+4) ∧
      (∀ (θ : Fin 4 → ℝ) (a : Osc (4+4)) (s : Osc (n-4)),
        coordinateUnitary (selectedResetRotation i θ) (D.pair a s) =
          D.pair (coordinateUnitary (resetCoordinateRotation θ) a) s) ∧
      ∀ (q p : Coord (4+4)) (u v : Coord (n-4)),
        let E := selectResetCoordinates i
        D.left.pull (unitaryOp (weylCoord 1 q p)) * D.right.pull (unitaryOp (weylCoord 1 u v)) =
          unitaryOp (weylCoord 1 (E (joinCoord q u)) (E (joinCoord p v))) := by
  obtain ⟨D, hVac, hW⟩ := joinWeyl_split_dims (4+4) (n-4)
  let E := selectResetCoordinates i
  let T : Unitary (oscillatorSpace (n+4)) (oscillatorSpace ((4+4)+(n-4))) :=
    reindexCoordinateUnitary E
  refine ⟨transportSplit D T, reindexedSplit_vacuum E D hVac, ?_, reindexedSplit_weyl E D hW⟩
  intro θ a s
  change coordinateUnitary (selectedResetRotation i θ) (T.symm (D.pair a s)) =
    T.symm (D.pair (coordinateUnitary (resetCoordinateRotation θ) a) s)
  have h := selectedResetFactor_rotation i θ (D.pair a s)
  refine h.trans (congrArg T.symm ?_)
  exact blockCoordinateUnitary_pair (resetCoordinateRotation θ) D hVac hW a s

end QG.Scalar.Laboratory
