import QG.Scalar.Laboratory.Paths.PathCoordinateJoin
import QG.Scalar.Laboratory.Paths.PathRotationVacuum

/-! Exact covariance and the positive full-swap endpoint of the two coordinate legs. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Recognition Witness

variable {n : ℕ}

private def halfTurnAngles : Fin n → ℝ := fun _ => Real.pi / 2

theorem coordinateUnitary_refl :
    coordinateUnitary (LinearIsometryEquiv.refl ℝ (Coord n)) = LinearIsometryEquiv.refl ℂ (Osc n) := by
  apply LinearIsometryEquiv.ext
  intro f
  apply Lp.ext
  exact coordinateUnitary_ae (LinearIsometryEquiv.refl ℝ (Coord n)) f

theorem resetCoordinateRotation_symm (θ : Fin n → ℝ) :
    (resetCoordinateRotation θ).symm = resetCoordinateRotation (-θ) := by
  apply LinearIsometryEquiv.ext
  intro x
  rfl

private theorem resetEndpoint_inverse_join (q u : Coord n) :
    (resetCoordinateRotation halfTurnAngles).symm (joinCoord q u) = joinCoord (-u) q := by
  rw [resetCoordinateRotation_symm]
  apply PiLp.ext
  rw [Fin.forall_fin_add]
  constructor <;> intro i
  · rw [resetCoordinateRotation_left, joinCoord_left, joinCoord_right, joinCoord_left]
    simp [halfTurnAngles, PiLp.neg_apply]
  · rw [resetCoordinateRotation_right, joinCoord_right, joinCoord_left, joinCoord_right]
    simp [halfTurnAngles]

private theorem coordinateUnitary_apply_weyl (e : Coord n ≃ₗᵢ[ℝ] Coord n)
    (q p : Coord n) (a : Osc n) :
    coordinateUnitary e (weylCoord 1 q p a) =
      weylCoord 1 (e.symm q) (e.symm p) (coordinateUnitary e a) := by
  have h := coordinateUnitary_weyl e.symm 1 q p (coordinateUnitary e a)
  rw [← coordinateUnitary_symm e, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.symm_apply_apply] at h
  exact h

open private coordinateVacuum_spec from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private coordinateAction from QG.Scalar.Laboratory.Paths.PathMemoryComplete

variable (D : Split (oscillatorSpace n) (oscillatorSpace n) (oscillatorSpace (n+n)))
  (hv : D.pair (coordinateVacuum n) (coordinateVacuum n) = coordinateVacuum (n+n))
  (hw : ∀ q p u v : Coord n,
    D.left.pull (unitaryOp (weylCoord 1 q p)) *
      D.right.pull (unitaryOp (weylCoord 1 u v)) =
        unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v)))

include hv hw in
private theorem joined_coherent_pair (q p u v : Coord n) :
    D.pair (weylCoord 1 q p (coordinateVacuum n)) (weylCoord 1 u v (coordinateVacuum n)) =
      weylCoord 1 (joinCoord q u) (joinCoord p v) (coordinateVacuum (n+n)) := by
  have h := DFunLike.congr_fun (hw q p u v) (D.pair (coordinateVacuum n) (coordinateVacuum n))
  rw [mul_apply_eq_comp, D.second, D.first] at h
  exact h.trans (congrArg (weylCoord 1 (joinCoord q u) (joinCoord p v)) hv)

private theorem coordinate_flip_exists {H K : Hilbert} (D : Split H H K) (P : Unitary H H) :
    ∃ V : Unitary K K, ∀ a b, V (D.pair a b) = D.pair (P b) a := by
  let g (p : H.E × H.E) := D.pair (P p.2) p.1
  have hg : Total g := by
    apply (totalSpan _).mpr
    apply ((totalSpan _).mp (pairTotal D)).mono
    apply Submodule.span_mono
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact ⟨(y, P.symm x), congrArg (fun v => D.pair v y) (P.apply_symm_apply x)⟩
  obtain ⟨V,hV⟩ := totalEquiv (pairTotal D) hg (by
    ext i j
    simp only [Matrix.gram_apply, g, D.inner, P.inner_map_map]
    exact mul_comm _ _)
  exact ⟨V, fun x y => hV (x,y)⟩

private theorem coordinateNeg_weyl_vacuum (q p : Coord n) :
    coordinateUnitary (LinearIsometryEquiv.neg ℝ (E := Coord n))
        (weylCoord 1 q p (coordinateVacuum n)) =
      weylCoord 1 (-q) (-p) (coordinateVacuum n) := by
  let P := LinearIsometryEquiv.neg ℝ (E := Coord n)
  let g : Osc n := coordinateVacuum n
  change coordinateUnitary P (weylCoord 1 q p g) = weylCoord 1 (-q) (-p) g
  rw [coordinateUnitary_apply_weyl]
  exact congrArg (weylCoord 1 (-q) (-p)) (coordinateUnitary_preserves_vacuum P)

private theorem rotateJoinedWeylVacuum (q p u v : Coord n) :
    coordinateUnitary (resetCoordinateRotation halfTurnAngles)
        (weylCoord 1 (joinCoord q u) (joinCoord p v) (coordinateVacuum (n+n))) =
      weylCoord 1 (joinCoord (-u) q) (joinCoord (-v) p) (coordinateVacuum (n+n)) := by
  let g : Osc (n+n) := coordinateVacuum (n+n)
  change coordinateUnitary (resetCoordinateRotation halfTurnAngles)
      (weylCoord 1 (joinCoord q u) (joinCoord p v) g) =
    weylCoord 1 (joinCoord (-u) q) (joinCoord (-v) p) g
  rw [coordinateUnitary_apply_weyl, resetEndpoint_inverse_join, resetEndpoint_inverse_join]
  exact congrArg (weylCoord 1 (joinCoord (-u) q) (joinCoord (-v) p))
    (coordinateUnitary_preserves_vacuum (resetCoordinateRotation halfTurnAngles))

include hv hw in
private theorem joined_reset_coherent (q p u v : Coord n) :
    coordinateUnitary (resetCoordinateRotation halfTurnAngles)
      (D.pair (weylCoord 1 q p (coordinateVacuum n)) (weylCoord 1 u v (coordinateVacuum n))) =
      D.pair (coordinateUnitary (LinearIsometryEquiv.neg ℝ (E := Coord n))
          (weylCoord 1 u v (coordinateVacuum n))) (weylCoord 1 q p (coordinateVacuum n)) := by
  rw [joined_coherent_pair D hv hw q p u v, rotateJoinedWeylVacuum,
    coordinateNeg_weyl_vacuum, joined_coherent_pair D hv hw (-u) (-v) q p]

include hv hw in
/-- At the full positive reset angle, the old field transfers to memory
with positive sign and the fresh coordinate packet transfers with inversion. -/
theorem joined_reset_endpoint (a b : Osc n) :
    coordinateUnitary (resetCoordinateRotation halfTurnAngles) (D.pair a b) =
      D.pair (coordinateUnitary (LinearIsometryEquiv.neg ℝ (E := Coord n)) b) a := by
  let U : Unitary (oscillatorSpace (n+n)) (oscillatorSpace (n+n)) :=
    coordinateUnitary (resetCoordinateRotation halfTurnAngles)
  let P : Unitary (oscillatorSpace n) (oscillatorSpace n) :=
    coordinateUnitary (LinearIsometryEquiv.neg ℝ (E := Coord n))
  obtain ⟨V,hV⟩ := coordinate_flip_exists D P
  let g (z : PhaseSpace n) : Osc n := (coordinateAction n).W z (coordinateVacuum n)
  have hg : Total g := (coordinateVacuum_spec n).2
  have hUV : U = V := by
    apply unitaryOnTotal (pair_total_of_total D hg hg)
    rintro ⟨z,t⟩
    rw [hV (g z) (g t)]
    exact joined_reset_coherent D hv hw z.fst z.snd t.fst t.snd
  change U (D.pair a b) = D.pair (P b) a
  exact DFunLike.congr_fun hUV (D.pair a b) |>.trans (hV a b)

end QG.Scalar.Laboratory
