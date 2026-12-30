import QG.Scalar.Laboratory.Resets.ResetGraphLowerRows
import QG.Scalar.Laboratory.Resets.ResetCoordinateReindex

/-! Permute the memory past the field tail on the original coordinate carrier. -/

noncomputable section

open scoped InnerProductSpace BigOperators ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Oscillator Approximation Recognition Witness Spectral
open private coordinateId from QG.Scalar.Laboratory.Resets.ResetNumber
open private cBasis cCoeff cCoeff_step cCoh from QG.Scalar.Laboratory.Resets.JoinedHermite
open private coordinateVacuum_spec from QG.Scalar.Laboratory.Paths.PathCoordinateJoin
open private num from QG.Scalar.Laboratory.Resets.ResetHeadNumberGraph

variable {n m : ℕ}

private abbrev indexCoordinates (e : Fin n ≃ Fin m) : Coord n ≃ₗᵢ[ℝ] Coord m :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e

private abbrev indexUnitary (e : Fin n ≃ Fin m) : Unitary (oscillatorSpace m) (oscillatorSpace n) :=
  reindexCoordinateUnitary (indexCoordinates e)

private abbrev indexOccupation (e : Fin n ≃ Fin m) (a : Occupation m) : Occupation n := a ∘ e

private theorem indexOccupation_surjective (e : Fin n ≃ Fin m) :
    Function.Surjective (indexOccupation e) := by
  intro a
  exact ⟨a ∘ e.symm, funext fun j => congrArg a (e.symm_apply_apply j)⟩

private theorem indexOccupation_step (e : Fin n ≃ Fin m) (a : Occupation m) (j : Fin n) :
    indexOccupation e (a + step (e j)) = indexOccupation e a + step j := by
  funext k
  simp [indexOccupation, step, Pi.single_apply, e.injective.eq_iff]

private theorem indexOccupation_level (e : Fin n ≃ Fin m) (a : Occupation m) :
    level (indexOccupation e a) = level a := Fintype.sum_equiv e _ _ fun _ => rfl

private def indexPhase (e : Fin n ≃ Fin m) (z : PhaseSpace m) : PhaseSpace n :=
  WithLp.toLp 2 ((indexCoordinates e).symm z.fst, (indexCoordinates e).symm z.snd)

private theorem indexCoordinates_symm_read (e : Fin n ≃ Fin m) (x : Coord m) (j : Fin n) :
    (indexCoordinates e).symm x j = x (e j) := by
  have h : indexCoordinates e ((indexCoordinates e).symm x) (e j) = (indexCoordinates e).symm x j := by
    simp [indexCoordinates, LinearIsometryEquiv.piLpCongrLeft_apply]
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h.symm

private theorem indexPhase_weight (e : Fin n ≃ Fin m) (z : PhaseSpace m) :
    weightG 1 (indexPhase e z) = weightG 1 z := by
  have h : ‖indexPhase e z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [WithLp.prod_inner_apply, indexPhase, LinearIsometryEquiv.inner_map_map]
    rfl
  rw [weightG, weightG, h]

set_option backward.isDefEq.respectTransparency false in
private theorem indexCoh (e : Fin n ≃ Fin m) (z : PhaseSpace m) :
    indexUnitary e (cCoh z) = cCoh (indexPhase e z) := by
  change reindexCoordinateUnitary (indexCoordinates e) (weylCoord 1 z.fst z.snd (coordinateVacuum m)) =
    weylCoord 1 ((indexCoordinates e).symm z.fst) ((indexCoordinates e).symm z.snd) (coordinateVacuum n)
  rw [reindexCoordinateUnitary_apply_weyl, reindexCoordinateUnitary_vacuum]

private theorem indexCoeff (e : Fin n ≃ Fin m) (z : PhaseSpace m) (a : Occupation m) :
    cCoeff (indexPhase e z) (indexOccupation e a) = cCoeff z a := by
  induction a using occupation_induction with
  | zero =>
    change ⟪coordinateVacuum n, cCoh (indexPhase e z)⟫_ℂ = ⟪coordinateVacuum m, cCoh z⟫_ℂ
    rw [(coordinateVacuum_spec n).1, (coordinateVacuum_spec m).1, indexPhase_weight]
  | succ a i ih =>
    let j := e.symm i
    have hj : e j = i := e.apply_symm_apply i
    have hStep : indexOccupation e (a + step i) = indexOccupation e a + step j := by
      rw [← hj, indexOccupation_step]
    have hSize : normalization 1 (indexOccupation e a) j = normalization 1 a i := by
      simp only [normalization, indexOccupation, Function.comp_apply, hj]
    have hq : (indexPhase e z).fst j = z.fst i := by
      change (indexCoordinates e).symm z.fst j = _
      rw [indexCoordinates_symm_read, hj]
    have hp : (indexPhase e z).snd j = z.snd i := by
      change (indexCoordinates e).symm z.snd j = _
      rw [indexCoordinates_symm_read, hj]
    apply mul_left_cancel₀ (normalization_ne one_pos a i)
    rw [hStep, ← hSize, cCoeff_step, hq, hp, ih, hSize, cCoeff_step]

set_option backward.isDefEq.respectTransparency false in
private theorem indexHermite (e : Fin n ≃ Fin m) (a : Occupation m) :
    indexUnitary e (cBasis m a) = cBasis n (indexOccupation e a) := by
  apply eqByTotal (coordinateVacuum_spec n).2
  intro z
  let y : PhaseSpace m := WithLp.toLp 2 (indexCoordinates e z.fst, indexCoordinates e z.snd)
  have hPhase : indexPhase e y = z := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext ((indexCoordinates e).symm_apply_apply z.fst)
      ((indexCoordinates e).symm_apply_apply z.snd)
  have hC := (indexCoh e y).trans (congrArg (fun v => cCoh v) hPhase)
  change ⟪cCoh z, indexUnitary e (cBasis m a)⟫_ℂ = ⟪cCoh z, cBasis n (indexOccupation e a)⟫_ℂ
  rw [← hC, (indexUnitary e).inner_map_map, hC]
  have he := congrArg conj (indexCoeff e y a)
  simpa only [hPhase, cCoeff, inner_conj_symm] using he.symm

private theorem indexRepr (e : Fin n ≃ Fin m) (a : Occupation m) (x : (oscillatorSpace m).E) :
    (cBasis n).repr (indexUnitary e x) (indexOccupation e a) = (cBasis m).repr x a := by
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, ← indexHermite,
    (indexUnitary e).inner_map_map]

private theorem indexNumberGraph (e : Fin n ≃ Fin m) (x w : (oscillatorSpace m).E) :
    Graph (num n) (indexUnitary e x) (indexUnitary e w) ↔ Graph (num m) x w := by
  rw [numberOp_graph one_pos (coordinateId n), numberOp_graph one_pos (coordinateId m)]
  have hWeight (a : Occupation m) : powerWeight 1 (indexOccupation e a) = powerWeight 1 a := by
    simp only [powerWeight, indexOccupation_level]
  constructor
  · intro h a
    simpa only [indexRepr, hWeight] using h (indexOccupation e a)
  · intro h b
    obtain ⟨a, rfl⟩ := indexOccupation_surjective e b
    simpa only [indexRepr, hWeight] using h a

set_option backward.isDefEq.respectTransparency false in
private theorem indexGraphLower (e : Fin n ≃ Fin m) (j : Fin n) {x w : (oscillatorSpace m).E}
    (hx : Graph (num m) x w) :
    coordinateGraphLower j (indexUnitary e w) = indexUnitary e (coordinateGraphLower (e j) w) := by
  apply eqByTotal (basisTotal (cBasis n))
  intro b
  obtain ⟨a, rfl⟩ := indexOccupation_surjective e b
  rw [coordinateGraphLower_coeff j _ ((indexNumberGraph e x w).mpr hx),
    ← indexOccupation_step, ← indexHermite e (a + step (e j)), (indexUnitary e).inner_map_map,
    ← indexHermite e a, (indexUnitary e).inner_map_map, coordinateGraphLower_coeff _ _ hx]
  rfl

/-- The working indices `(field head + memory) + field tail` read the
same modes in the original `(field head + field tail) + memory` carrier. -/
def resetMemoryIndex (m k : ℕ) : Fin (m + 4 + k) ≃ Fin (m + k + 4) :=
  finSumFinEquiv.symm.trans <|
    ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin k))).trans
      ((Equiv.sumAssoc (Fin m) (Fin 4) (Fin k)).trans
        ((Equiv.sumCongr (Equiv.refl (Fin m)) (Equiv.sumComm (Fin 4) (Fin k))).trans
          ((Equiv.sumAssoc (Fin m) (Fin k) (Fin 4)).symm.trans
            ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin 4))).trans finSumFinEquiv)))))

@[simp] theorem resetMemoryIndex_head {m k : ℕ} (i : Fin m) :
    resetMemoryIndex m k (Fin.castAdd k (Fin.castAdd 4 i)) = Fin.castAdd 4 (Fin.castAdd k i) := by
  simp [resetMemoryIndex, finSumFinEquiv_symm_apply_castAdd]

@[simp] theorem resetMemoryIndex_memory {m k : ℕ} (i : Fin 4) :
    resetMemoryIndex m k (Fin.castAdd k (Fin.natAdd m i)) = Fin.natAdd (m + k) i := by
  simp [resetMemoryIndex, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]

@[simp] theorem resetMemoryIndex_tail {m k : ℕ} (i : Fin k) :
    resetMemoryIndex m k (Fin.natAdd (m + 4) i) = Fin.castAdd 4 (Fin.natAdd m i) := by
  simp [resetMemoryIndex, finSumFinEquiv_symm_apply_natAdd]

/-- The ordinary coordinate isometry from working to original order.
Pullback along it moves a joined column to working order. -/
def resetMemoryCoordinates (m k : ℕ) : Coord (m + 4 + k) ≃ₗᵢ[ℝ] Coord (m + k + 4) :=
  indexCoordinates (resetMemoryIndex m k)

/-- The coordinate isometry sends each joined Weyl argument to the same
physical field and memory coordinates in the original order. -/
theorem resetMemoryCoordinates_join {m k : ℕ} (q : Coord m) (r : Coord k) (s : Coord 4) :
    resetMemoryCoordinates m k (joinCoord (joinCoord q s) r) = joinCoord (joinCoord q r) s := by
  apply PiLp.ext
  intro j
  obtain ⟨i, rfl⟩ := (resetMemoryIndex m k).surjective j
  have hr : resetMemoryCoordinates m k (joinCoord (joinCoord q s) r) (resetMemoryIndex m k i) =
      joinCoord (joinCoord q s) r i := by
    simp [resetMemoryCoordinates, indexCoordinates, LinearIsometryEquiv.piLpCongrLeft_apply]
  rw [hr]
  cases i using Fin.addCases with
  | left i =>
    cases i using Fin.addCases <;>
      simp only [resetMemoryIndex_head, resetMemoryIndex_memory, joinCoord_left, joinCoord_right]
  | right i => simp only [resetMemoryIndex_tail, joinCoord_left, joinCoord_right]

/-- The actual Lebesgue-unitary pullback, from original to working order. -/
def resetMemoryReindex (m k : ℕ) :
    Unitary (oscillatorSpace (m + k + 4)) (oscillatorSpace (m + 4 + k)) :=
  reindexCoordinateUnitary (resetMemoryCoordinates m k)

set_option backward.isDefEq.respectTransparency false in
/-- The same pullback transports the complete Weyl with its three
physical momentum and position factors in the corresponding order. -/
theorem resetMemoryReindex_weyl {m k : ℕ} (h : ℝ) (q p : Coord m) (r s : Coord k)
    (u v : Coord 4) (x : (oscillatorSpace (m + k + 4)).E) :
    resetMemoryReindex m k (weylCoord h (joinCoord (joinCoord q r) u) (joinCoord (joinCoord p s) v) x) =
      weylCoord h (joinCoord (joinCoord q u) r) (joinCoord (joinCoord p v) s) (resetMemoryReindex m k x) := by
  change reindexCoordinateUnitary (resetMemoryCoordinates m k)
    (weylCoord h (joinCoord (joinCoord q r) u) (joinCoord (joinCoord p s) v) x) = _
  rw [← resetMemoryCoordinates_join q r u, ← resetMemoryCoordinates_join p s v,
    reindexCoordinateUnitary_apply_weyl, LinearIsometryEquiv.symm_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]
  rfl

private theorem resetMemoryIndex_occupation {m k : ℕ} (a : Occupation m) (r : Occupation k)
    (s : Occupation 4) :
    indexOccupation (resetMemoryIndex m k) (joinOccupation (joinOccupation a r) s) =
      joinOccupation (joinOccupation a s) r := by
  funext j
  change joinOccupation (joinOccupation a r) s (resetMemoryIndex m k j) = _
  cases j using Fin.addCases with
  | left j =>
    cases j using Fin.addCases <;>
      simp only [resetMemoryIndex_head, resetMemoryIndex_memory, joinOccupation_left, joinOccupation_right]
  | right j => simp only [resetMemoryIndex_tail, joinOccupation_left, joinOccupation_right]

/-- Rebracket the two realizations of the actual triple pair using the
same coordinate pullback. Each basis pairing follows from the split's
vacuum and Weyl identities by `joinedHermite_pair`. -/
theorem resetMemoryReindex_pair {m k : ℕ}
    (F : Split (oscillatorSpace m) (oscillatorSpace k) (oscillatorSpace (m + k)))
    (J : Split (oscillatorSpace (m + k)) (oscillatorSpace 4) (oscillatorSpace (m + k + 4)))
    (D : Split (oscillatorSpace m) (oscillatorSpace 4) (oscillatorSpace (m + 4)))
    (C : Split (oscillatorSpace (m + 4)) (oscillatorSpace k) (oscillatorSpace (m + 4 + k)))
    (hF : ∀ a r, F.pair (cBasis m a) (cBasis k r) = cBasis (m + k) (joinOccupation a r))
    (hJ : ∀ a s, J.pair (cBasis (m + k) a) (cBasis 4 s) = cBasis (m + k + 4) (joinOccupation a s))
    (hD : ∀ a s, D.pair (cBasis m a) (cBasis 4 s) = cBasis (m + 4) (joinOccupation a s))
    (hC : ∀ a r, C.pair (cBasis (m + 4) a) (cBasis k r) = cBasis (m + 4 + k) (joinOccupation a r))
    (u : (oscillatorSpace m).E) (v : (oscillatorSpace k).E) (w : (oscillatorSpace 4).E) :
    resetMemoryReindex m k (J.pair (F.pair u v) w) = C.pair (D.pair u w) v := by
  let T := resetMemoryReindex m k
  let L := T.toLinearIsometry.toContinuousLinearMap
  have hb (a : Occupation m) (r : Occupation k) (s : Occupation 4) :
      T (J.pair (F.pair (cBasis m a) (cBasis k r)) (cBasis 4 s)) =
        C.pair (D.pair (cBasis m a) (cBasis 4 s)) (cBasis k r) := by
    rw [hF, hJ, hD, hC]
    change indexUnitary (resetMemoryIndex m k) (cBasis (m + k + 4) (joinOccupation (joinOccupation a r) s)) = _
    rw [indexHermite, resetMemoryIndex_occupation]
  have h1 (r : Occupation k) (s : Occupation 4) :
      L.comp ((pairWith J (cBasis 4 s)).comp (pairWith F (cBasis k r))) =
        (pairWith C (cBasis k r)).comp (pairWith D (cBasis 4 s)) := by
    apply onTotal (basisTotal (cBasis m))
    exact fun a => hb a r s
  have h2 (s : Occupation 4) :
      L.comp ((pairWith J (cBasis 4 s)).comp (pairWith (Records.swapLegs F) u)) =
        pairWith (Records.swapLegs C) (D.pair u (cBasis 4 s)) := by
    apply onTotal (basisTotal (cBasis k))
    exact fun r => DFunLike.congr_fun (h1 r s) u
  have h3 : L.comp (pairWith (Records.swapLegs J) (F.pair u v)) =
      (pairWith C v).comp (pairWith (Records.swapLegs D) u) := by
    apply onTotal (basisTotal (cBasis 4))
    exact fun s => DFunLike.congr_fun (h2 s) v
  exact DFunLike.congr_fun h3 w

/-- The maximal first number graph is carried in both directions by
the same permutation, with no change in graph norm. -/
theorem resetMemoryReindex_firstNumberGraph {m k : ℕ} (x w : (oscillatorSpace (m + k + 4)).E) :
    Graph (num (m + 4 + k)) (resetMemoryReindex m k x) (resetMemoryReindex m k w) ↔
      Graph (num (m + k + 4)) x w :=
  indexNumberGraph (resetMemoryIndex m k) x w

/-- Each graph lowering is carried to the actual matching physical
coordinate, including the spectator and memory coordinates. -/
theorem resetMemoryReindex_graphLower {m k : ℕ} (j : Fin (m + 4 + k))
    {x w : (oscillatorSpace (m + k + 4)).E} (hx : Graph (num (m + k + 4)) x w) :
    coordinateGraphLower j (resetMemoryReindex m k w) =
      resetMemoryReindex m k (coordinateGraphLower (resetMemoryIndex m k j) w) :=
  indexGraphLower (resetMemoryIndex m k) j hx

/-- A field row keeps its original Gram index. This embedding selects its
working coordinate after the memory block is moved. -/
def resetMemoryFieldIndex (m k : ℕ) : Fin (m + k) ↪ Fin (m + 4 + k) :=
  (Fin.castAddEmb 4).trans (resetMemoryIndex m k).symm.toEmbedding

@[simp] theorem resetMemoryFieldIndex_head {m k : ℕ} (i : Fin m) :
    resetMemoryFieldIndex m k (Fin.castAdd k i) = Fin.castAdd k (Fin.castAdd 4 i) := by
  apply (resetMemoryIndex m k).injective
  simp [resetMemoryFieldIndex]

@[simp] theorem resetMemoryFieldIndex_tail {m k : ℕ} (i : Fin k) :
    resetMemoryFieldIndex m k (Fin.natAdd m i) = Fin.natAdd (m + 4) i := by
  apply (resetMemoryIndex m k).injective
  simp [resetMemoryFieldIndex]

/-- The same original field Gram, including couplings between the head
and the tail, reads exactly the same form after the permutation. -/
theorem resetMemoryReindex_fieldGram {m k : ℕ} (G : Fin (m + k) → Fin (m + k) → ℂ)
    {x w : (oscillatorSpace (m + k + 4)).E} (hx : Graph (num (m + k + 4)) x w) :
    (∑ i, ∑ j, G i j *
      ⟪coordinateGraphLower (resetMemoryFieldIndex m k i) (resetMemoryReindex m k w),
        coordinateGraphLower (resetMemoryFieldIndex m k j) (resetMemoryReindex m k w)⟫_ℂ).re =
    (∑ i, ∑ j, G i j *
      ⟪coordinateGraphLower (Fin.castAdd 4 i) w, coordinateGraphLower (Fin.castAdd 4 j) w⟫_ℂ).re := by
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [resetMemoryReindex_graphLower _ hx, resetMemoryReindex_graphLower _ hx,
    LinearIsometryEquiv.inner_map_map]
  simp [resetMemoryFieldIndex]

end QG.Scalar.Laboratory
