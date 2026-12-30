import QG.Scalar.Laboratory.Paths.PathDoubleRotation
import QG.Scalar.Laboratory.Paths.PathRebracket

/-! A finite orthogonal transformation acting on a coordinate block and
leaving the other oscillator coordinates untouched. -/

noncomputable section
open Filter
open scoped InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Recognition Witness Records

open private joinCoord_add joinCoord_onto from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private coordinateVacuum_spec pair_total_of_total from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private coordinateAction from QG.Scalar.Laboratory.Paths.PathMemoryComplete
open private coordinateUnitary_apply_weyl from QG.Scalar.Laboratory.Paths.PathDoubleRotation

variable {n m : ℕ}

private def blockLeft (x : Coord (n+m)) : Coord n :=
  WithLp.toLp 2 (fun i => x (Fin.castAdd m i))

private def blockRight (x : Coord (n+m)) : Coord m :=
  WithLp.toLp 2 (fun i => x (Fin.natAdd n i))

private theorem blockLeft_join (q : Coord n) (p : Coord m) : blockLeft (joinCoord q p) = q :=
  PiLp.ext fun i => joinCoord_left q p i

private theorem blockRight_join (q : Coord n) (p : Coord m) : blockRight (joinCoord q p) = p :=
  PiLp.ext fun i => joinCoord_right q p i

private theorem blockJoin (x : Coord (n+m)) : joinCoord (blockLeft x) (blockRight x) = x := by
  obtain ⟨a,b,rfl⟩ := joinCoord_onto x
  rw [blockLeft_join, blockRight_join]

private theorem joinCoord_smul (a : ℝ) (q : Coord n) (p : Coord m) :
    joinCoord (a • q) (a • p) = a • joinCoord q p := by
  apply PiLp.ext
  rw [Fin.forall_fin_add]
  exact ⟨fun i => by simp only [joinCoord_left, PiLp.smul_apply],
    fun i => by simp only [joinCoord_right, PiLp.smul_apply]⟩

private theorem joinCoord_norm_sq (q : Coord n) (p : Coord m) :
    ‖joinCoord q p‖ ^ 2 = ‖q‖ ^ 2 + ‖p‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, joinCoord_left, joinCoord_right]

/-- Apply an orthogonal transformation on the first summand. -/
def blockCoordinate (m : ℕ) (e : Coord n ≃ₗᵢ[ℝ] Coord n) :
    Coord (n+m) ≃ₗᵢ[ℝ] Coord (n+m) where
  toFun x := joinCoord (e (blockLeft x)) (blockRight x)
  invFun x := joinCoord (e.symm (blockLeft x)) (blockRight x)
  left_inv x := by
    dsimp only
    rw [blockLeft_join, blockRight_join, e.symm_apply_apply, blockJoin]
  right_inv x := by
    dsimp only
    rw [blockLeft_join, blockRight_join, e.apply_symm_apply, blockJoin]
  map_add' x y := by
    obtain ⟨q,p,rfl⟩ := joinCoord_onto x
    obtain ⟨u,v,rfl⟩ := joinCoord_onto y
    change joinCoord (e (blockLeft (joinCoord q p + joinCoord u v)))
      (blockRight (joinCoord q p + joinCoord u v)) =
        joinCoord (e (blockLeft (joinCoord q p))) (blockRight (joinCoord q p)) +
          joinCoord (e (blockLeft (joinCoord u v))) (blockRight (joinCoord u v))
    have h := (joinCoord_add q u p v).symm
    rw [h]
    simp only [blockLeft_join, blockRight_join, map_add]
    exact joinCoord_add _ _ _ _
  map_smul' a x := by
    obtain ⟨q,p,rfl⟩ := joinCoord_onto x
    change joinCoord (e (blockLeft (a • joinCoord q p))) (blockRight (a • joinCoord q p)) =
      a • joinCoord (e (blockLeft (joinCoord q p))) (blockRight (joinCoord q p))
    have h := (joinCoord_smul a q p).symm
    rw [h]
    simp only [blockLeft_join, blockRight_join, map_smul]
    exact joinCoord_smul _ _ _
  norm_map' x := by
    obtain ⟨q,p,rfl⟩ := joinCoord_onto x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖joinCoord (e (blockLeft (joinCoord q p))) (blockRight (joinCoord q p))‖ ^ 2 = _
    rw [blockLeft_join, blockRight_join, joinCoord_norm_sq, joinCoord_norm_sq, e.norm_map]

theorem blockCoordinate_join (e : Coord n ≃ₗᵢ[ℝ] Coord n) (q : Coord n) (p : Coord m) :
    blockCoordinate m e (joinCoord q p) = joinCoord (e q) p := by
  change joinCoord (e (blockLeft (joinCoord q p))) (blockRight (joinCoord q p)) = _
  rw [blockLeft_join, blockRight_join]

theorem blockCoordinate_symm (e : Coord n ≃ₗᵢ[ℝ] Coord n) :
    (blockCoordinate m e).symm = blockCoordinate m e.symm := by
  ext x
  rfl

/-- The oscillator lift acts by the same coordinate change on the first
factor of the ordinary product split. -/
theorem blockCoordinateUnitary_pair (e : Coord n ≃ₗᵢ[ℝ] Coord n)
    (D : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n+m)))
    (hv : D.pair (coordinateVacuum n) (coordinateVacuum m) = coordinateVacuum (n+m))
    (hw : ∀ (q p : Coord n) (u v : Coord m),
      D.left.pull (unitaryOp (weylCoord 1 q p)) *
        D.right.pull (unitaryOp (weylCoord 1 u v)) =
          unitaryOp (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (a : Osc n) (b : Osc m) :
    coordinateUnitary (blockCoordinate m e) (D.pair a b) =
      D.pair (coordinateUnitary e a) b := by
  let U : Unitary (oscillatorSpace (n+m)) (oscillatorSpace (n+m)) :=
    coordinateUnitary (blockCoordinate m e)
  let V := pathLiftRotation D (coordinateUnitary e)
  have hpair (q p : Coord n) (u v : Coord m) :
      D.pair (weylCoord 1 q p (coordinateVacuum n)) (weylCoord 1 u v (coordinateVacuum m)) =
        weylCoord 1 (joinCoord q u) (joinCoord p v) (coordinateVacuum (n+m)) := by
    have h := DFunLike.congr_fun (hw q p u v)
      (D.pair (coordinateVacuum n) (coordinateVacuum m))
    rw [mul_apply_eq_comp, D.second, D.first] at h
    exact h.trans (congrArg (weylCoord 1 (joinCoord q u) (joinCoord p v)) hv)
  have hUV : U = V := by
    let f (z : PhaseSpace n) : Osc n := (coordinateAction n).W z (coordinateVacuum n)
    let g (z : PhaseSpace m) : Osc m := (coordinateAction m).W z (coordinateVacuum m)
    have hf : Total f := (coordinateVacuum_spec n).2
    have hg : Total g := (coordinateVacuum_spec m).2
    apply unitaryOnTotal (pair_total_of_total D hf hg)
    rintro ⟨z,w⟩
    change U (D.pair (weylCoord 1 z.fst z.snd (coordinateVacuum n))
      (weylCoord 1 w.fst w.snd (coordinateVacuum m))) =
      V (D.pair (weylCoord 1 z.fst z.snd (coordinateVacuum n))
        (weylCoord 1 w.fst w.snd (coordinateVacuum m)))
    let a' : (oscillatorSpace n).E := weylCoord 1 z.fst z.snd (coordinateVacuum n)
    let b' : (oscillatorSpace m).E := weylCoord 1 w.fst w.snd (coordinateVacuum m)
    refine Eq.trans ?_ (pathLiftRotation_pair D (coordinateUnitary e) a' b').symm
    change coordinateUnitary (blockCoordinate m e) (D.pair a' b') =
      D.pair (coordinateUnitary e a') b'
    let gN : Osc n := coordinateVacuum n
    let gNM : Osc (n+m) := coordinateVacuum (n+m)
    have hVac : coordinateUnitary (blockCoordinate m e) gNM = gNM :=
      coordinateUnitary_preserves_vacuum _
    have hVac' : coordinateUnitary e gN = gN := coordinateUnitary_preserves_vacuum _
    have hA : (D.pair a' b' : Osc (n+m)) =
        weylCoord 1 (joinCoord z.fst w.fst) (joinCoord z.snd w.snd) gNM :=
      hpair z.fst z.snd w.fst w.snd
    rw [hA]
    change coordinateUnitary (blockCoordinate m e)
      (weylCoord 1 (joinCoord z.fst w.fst) (joinCoord z.snd w.snd) gNM) =
      (D.pair (coordinateUnitary e (weylCoord 1 z.fst z.snd gN)) b' : Osc (n+m))
    rw [coordinateUnitary_apply_weyl, coordinateUnitary_apply_weyl, hVac, hVac',
      blockCoordinate_symm, blockCoordinate_join, blockCoordinate_join]
    exact (hpair (e.symm z.fst) (e.symm z.snd) w.fst w.snd).symm
  change U (D.pair a b) = _
  rw [hUV]
  exact pathLiftRotation_pair D _ a b

end QG.Scalar.Laboratory
