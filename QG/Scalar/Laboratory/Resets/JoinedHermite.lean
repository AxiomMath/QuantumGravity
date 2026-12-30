import QG.Scalar.Laboratory.Resets.CoordinateLowerSector
import QG.Scalar.Laboratory.Paths.PathCoordinateJoin

/-! The joined coordinate occupation basis is the tensor basis of the selected split. -/

noncomputable section
open scoped BigOperators InnerProductSpace ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Recognition Witness
open private coordinateId coordL2 from QG.Scalar.Laboratory.Resets.ResetNumber
open private joinPhase joinPhase_onto joinPhase_weight coordinateVacuum_spec
  from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private coordinateAction from QG.Scalar.Laboratory.Paths.PathMemoryComplete
open private normalizedLower normalizedLower_coeff from QG.Scalar.Laboratory.Resets.CoordinateLowerSector

variable {n m : ℕ}

private abbrev cBasis (n : ℕ) := occupationBasis one_pos (coordinateId n)

/-- Append the memory occupations after the ordinary field occupations. -/
def joinOccupation (a : Occupation n) (b : Occupation m) : Occupation (n+m) :=
  Fin.addCases a b

@[simp] theorem joinOccupation_left (a : Occupation n) (b : Occupation m) (i : Fin n) :
    joinOccupation a b (Fin.castAdd m i) = a i :=
  Fin.addCases_left i

@[simp] theorem joinOccupation_right (a : Occupation n) (b : Occupation m) (i : Fin m) :
    joinOccupation a b (Fin.natAdd n i) = b i :=
  Fin.addCases_right i

/-- Reading the field and memory occupation labels separately is an equivalence. -/
def joinOccupationEquiv (n m : ℕ) : Occupation n × Occupation m ≃ Occupation (n+m) where
  toFun p := joinOccupation p.1 p.2
  invFun a := (fun i => a (Fin.castAdd m i), fun j => a (Fin.natAdd n j))
  left_inv p := Prod.ext (funext fun i => joinOccupation_left p.1 p.2 i)
    (funext fun i => joinOccupation_right p.1 p.2 i)
  right_inv a := funext <| Fin.addCases
    (fun i => joinOccupation_left (fun k => a (Fin.castAdd m k)) (fun k => a (Fin.natAdd n k)) i)
    (fun j => joinOccupation_right (fun k => a (Fin.castAdd m k)) (fun k => a (Fin.natAdd n k)) j)

private theorem joinOccupation_zero : joinOccupation (0 : Occupation n) (0 : Occupation m) = 0 := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j
  · rw [joinOccupation_left]
    rfl
  · rw [joinOccupation_right]
    rfl

private theorem castAdd_ne_natAdd (i : Fin n) (j : Fin m) :
    Fin.castAdd m i ≠ Fin.natAdd n j := by
  intro h
  have e := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at e
  omega

private theorem joinStep_left (a : Occupation n) (b : Occupation m) (i : Fin n) :
    joinOccupation (a + step i) b = joinOccupation a b + step (Fin.castAdd m i) := by
  funext j
  refine Fin.addCases ?_ ?_ j <;> intro k
  · simp [step, Pi.single_apply]
  · simp [step, Ne.symm (castAdd_ne_natAdd i k)]

private theorem joinStep_right (a : Occupation n) (b : Occupation m) (i : Fin m) :
    joinOccupation a (b + step i) = joinOccupation a b + step (Fin.natAdd n i) := by
  funext j
  refine Fin.addCases ?_ ?_ j <;> intro k
  · simp [step, castAdd_ne_natAdd k i]
  · simp [step, Pi.single_apply]

private theorem joinSubStep_left (a : Occupation n) (b : Occupation m) (i : Fin n) :
    joinOccupation (a - step i) b = joinOccupation a b - step (Fin.castAdd m i) := by
  funext j
  refine Fin.addCases ?_ ?_ j <;> intro k
  · simp [step, Pi.single_apply]
  · simp [step, Ne.symm (castAdd_ne_natAdd i k)]

private abbrev cCoh (q : PhaseSpace n) : (oscillatorSpace n).E :=
  (coordinateAction n).W q (coordinateVacuum n)

private def cCoeff (z : PhaseSpace n) (a : Occupation n) : ℂ := ⟪cBasis n a, cCoh z⟫_ℂ

private theorem cCoeff_step (z : PhaseSpace n) (a : Occupation n) (i : Fin n) :
    normalization 1 a i * cCoeff z (a + step i) =
      ((z.fst i : ℂ) + Complex.I * (z.snd i : ℂ)) * cCoeff z a := by
  obtain ⟨d, hd⟩ := dense_axes
  let B := splitResolution d hd n 0
  let y : Label := (writeSlice B z.fst, writeSlice B z.snd)
  have hq : B.project y.1 = z.fst := project_written B _
  have hp : B.project y.2 = z.snd := project_written B _
  have he : ket one_pos B (coordinateId n) y = cCoh z := by
    change weylCoord 1 (B.project y.1) (B.project y.2) (coordinateVacuum n) = _
    rw [hq, hp]
    rfl
  have h := projection_step one_pos B (coordinateId n) y a i
  simp only [projectionCoeff, HilbertBasis.repr_apply_apply, waveSlot, hq, hp, he] at h
  exact h

private theorem cCoeff_join (z : PhaseSpace n) (w : PhaseSpace m) (a : Occupation n) (b : Occupation m) :
    cCoeff (joinPhase z w) (joinOccupation a b) = cCoeff z a * cCoeff w b := by
  induction a using occupation_induction with
  | zero =>
    induction b using occupation_induction with
    | zero =>
      rw [joinOccupation_zero, cCoeff, cCoeff, cCoeff]
      exact ((coordinateVacuum_spec (n+m)).1 (joinPhase z w)).trans
        ((joinPhase_weight z w).trans (congrArg₂ (· * ·)
          ((coordinateVacuum_spec n).1 z).symm ((coordinateVacuum_spec m).1 w).symm))
    | succ b j ih =>
      apply mul_left_cancel₀ (normalization_ne one_pos b j)
      have hc := cCoeff_step (joinPhase z w) (joinOccupation (0 : Occupation n) b) (Fin.natAdd n j)
      have hn : normalization 1 (joinOccupation (0 : Occupation n) b) (Fin.natAdd n j) =
          normalization 1 b j := by simp only [normalization, joinOccupation_right]
      have hq : (joinPhase z w).fst (Fin.natAdd n j) = w.fst j := joinCoord_right _ _ _
      have hp : (joinPhase z w).snd (Fin.natAdd n j) = w.snd j := joinCoord_right _ _ _
      rw [hn, hq, hp, ← joinStep_right, ih] at hc
      rw [hc, mul_left_comm (normalization 1 b j), cCoeff_step]
      ring
  | succ a i ih =>
    apply mul_left_cancel₀ (normalization_ne one_pos a i)
    have hc := cCoeff_step (joinPhase z w) (joinOccupation a b) (Fin.castAdd m i)
    have hn : normalization 1 (joinOccupation a b) (Fin.castAdd m i) = normalization 1 a i := by
      simp only [normalization, joinOccupation_left]
    have hq : (joinPhase z w).fst (Fin.castAdd m i) = z.fst i := joinCoord_left _ _ _
    have hp : (joinPhase z w).snd (Fin.castAdd m i) = z.snd i := joinCoord_left _ _ _
    rw [hn, hq, hp, ← joinStep_left, ih] at hc
    rw [hc, ← mul_assoc, ← cCoeff_step z a i, mul_assoc]

/-- The two Hermite labels give exactly the matching joined coordinate basis
vector for any split with the selected vacuum and full Weyl identities. -/
theorem joinedHermite_pair (C : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n+m)))
    (hV : C.pair (coordinateVacuum n) (coordinateVacuum m) = coordinateVacuum (n+m))
    (hW : ∀ q p : Coord n, ∀ u v : Coord m,
      C.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
        C.right.pull (unitaryOp (H := oscillatorSpace m) (weylCoord 1 u v)) =
          unitaryOp (H := oscillatorSpace (n+m)) (weylCoord 1 (joinCoord q u) (joinCoord p v)))
    (a : Occupation n) (b : Occupation m) :
    C.pair (cBasis n a) (cBasis m b) = cBasis (n+m) (joinOccupation a b) := by
  have hC (z : PhaseSpace n) (w : PhaseSpace m) :
      C.pair (cCoh z) (cCoh w) = cCoh (joinPhase z w) := by
    have h := DFunLike.congr_fun (hW z.fst z.snd w.fst w.snd)
      (C.pair (coordinateVacuum n) (coordinateVacuum m))
    rw [mul_apply_eq_comp, C.second, C.first] at h
    rw [hV] at h
    exact h
  apply eqByTotal (coordinateVacuum_spec (n+m)).2
  intro z
  obtain ⟨s,t,rfl⟩ := joinPhase_onto z
  change ⟪cCoh (joinPhase s t), C.pair (cBasis n a) (cBasis m b)⟫_ℂ =
    ⟪cCoh (joinPhase s t), cBasis (n+m) (joinOccupation a b)⟫_ℂ
  rw [← hC, C.inner, hC]
  have hc := congrArg conj (cCoeff_join s t a b)
  simpa only [cCoeff, map_mul, inner_conj_symm] using hc.symm

/-- Actual normalized coordinate lowering on the algebraic Hermite core. -/
theorem normalizedLower_realize (i : Fin n) (p : CorePoly n) :
    normalizedLower i (schwartzRealize one_pos p) =
      core one_pos (coordinateId n) (annihilate 1 i p) := by
  apply (cBasis n).repr.injective
  apply Subtype.ext
  funext a
  change (cBasis n).repr (normalizedLower i (schwartzRealize one_pos p)) a =
    (cBasis n).repr (core one_pos (coordinateId n) (annihilate 1 i p)) a
  rw [(cBasis n).repr_apply_apply, (cBasis n).repr_apply_apply, normalizedLower_coeff]
  have h := core_create_inner one_pos (coordinateId n) i (unitPoly one_pos (coordinateId n) a) p
  rw [unitPoly_create, map_smul, inner_smul_left, Complex.conj_ofReal,
    ← occupationBasis_apply, ← occupationBasis_apply] at h
  exact h

/-- With the exact joined basis vector, the partial lowering changes only
the field occupation and its normalized coefficient. -/
theorem joinedHermite_lower_left (C : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n+m)))
    (h : ∀ a b, C.pair (cBasis n a) (cBasis m b) = cBasis (n+m) (joinOccupation a b))
    (a : Occupation n) (b : Occupation m) (i : Fin n) :
    core one_pos (coordinateId (n+m)) (annihilate 1 (Fin.castAdd m i)
        (unitPoly one_pos (coordinateId (n+m)) (joinOccupation a b))) =
      C.pair (core one_pos (coordinateId n) (annihilate 1 i (unitPoly one_pos (coordinateId n) a)))
        (cBasis m b) := by
  simp only [unitPoly_annihilate, map_smul, joinOccupation_left, ← joinSubStep_left, ← occupationBasis_apply]
  rw [← h]
  exact ((pairWith C (cBasis m b)).map_smul _ _).symm

end QG.Scalar.Laboratory
