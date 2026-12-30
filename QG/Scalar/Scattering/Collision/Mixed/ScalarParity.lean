import QG.Scalar.Scattering.Trees.Vertices.Homogeneous
import QG.Scalar.Scattering.Trees.Vertices.Conjugation
import QG.Scalar.Scattering.Collision.Angular.Adjoint
import QG.Scalar.Scattering.PairComparison.Signed

/-! Scalar reflection commutes with the stationary recursion and leaves its
density invariant. In particular, the auxiliary mixed quartic has only mixed
two-particle outputs. -/

noncomputable section
open scoped Matrix.Norms.Frobenius Classical

namespace QG.Scalar.Scattering
open ScalarModel

private def scalarReflection : Mode ≃L[ℝ] Mode :=
  (ContinuousLinearEquiv.refl ℝ CTensor).prodCongr (ContinuousLinearEquiv.neg ℝ (M := ℂ))

private theorem scalarReflection_apply (v : Mode) :
    scalarReflection v = (v.1, -v.2) := rfl

private theorem complexD_neg (f : Four → ℂ) (i : Index) :
    complexD (-f) i = -complexD f i := by
  funext X
  simp [complexD, fderiv_neg]

private theorem gradProduct_scalarReflection (v : PlaneField) :
    gradProduct (scalarReflection ∘ v) 0 = gradProduct v 0 := by
  ext i j
  have hf : (fun X => (scalarReflection (v X)).2) = -(fun X => (v X).2) := rfl
  simp only [gradProduct, Matrix.of_apply, Function.comp_apply, hf, complexD_neg,
    Pi.neg_apply, neg_mul_neg]

private theorem euler_scalarReflection (c : Constants) (v : PlaneField) :
    euler c (scalarReflection ∘ v) = scalarReflection (euler c v) := by
  have hg : tensorMetric c (scalarReflection ∘ v) = tensorMetric c v := rfl
  have hf : (fun X => ((scalarReflection ∘ v) X).2) = -(fun X => (v X).2) := rfl
  rw [scalarReflection_apply]
  refine Prod.ext ?_ ?_
  · simp only [euler, hg, gradProduct_scalarReflection, Prod.smul_fst]
  · have hneg (a b : ℂ) : -a - -b = -(a - b) := by ring
    simp only [euler, hg, hf, complexD_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib,
      hneg, Prod.smul_snd, smul_neg]

private theorem lagrangian_scalarReflection (c : Constants) (v : PlaneField) :
    lagrangian c (scalarReflection ∘ v) = lagrangian c v := by
  have hg : tensorMetric c (scalarReflection ∘ v) = tensorMetric c v := rfl
  simp only [lagrangian, hg, gradProduct_scalarReflection]

private theorem scalarReflection_complex_smul (z : ℂ) (v : Mode) :
    scalarReflection (z • v) = z • scalarReflection v := by
  rw [scalarReflection_apply, scalarReflection_apply]
  exact Prod.ext rfl (by simp only [Prod.smul_snd, smul_neg])

private theorem scalarReflection_deDonder (p : ℝ) (v : Mode) :
    scalarReflection (deDonder p v) = deDonder p (scalarReflection v) := by
  simp only [deDonder, scalarReflection_apply, Prod.smul_fst, Prod.smul_snd]
  exact Prod.ext rfl (smul_neg _ _).symm

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem scalarReflection_insertWave (k : ι → Four) (A : Finset ι) (u : Mode)
    (t : ι → ℝ) (X : Four) :
    scalarReflection (insertWave k A u t X) = insertWave k A (scalarReflection u) t X := by
  simp only [insertWave, map_smul, scalarReflection_complex_smul]

private theorem coefficient_scalarReflection (A : Finset ι) (f : (ι → ℝ) → Mode) :
    coefficient A (scalarReflection ∘ f) = scalarReflection (coefficient A f) := by
  have hfold (L : List ι) :
      L.foldr (fun i F t => fderiv ℝ F t (Pi.single i 1)) (scalarReflection ∘ f) =
        scalarReflection ∘ L.foldr (fun i F t => fderiv ℝ F t (Pi.single i 1)) f := by
    induction L with
    | nil => rfl
    | cons i L ih =>
      simp only [List.foldr_cons, ih]
      funext t
      have he (F : (ι → ℝ) → Mode) :=
        scalarReflection.comp_fderiv (f := F) (x := t)
      exact congrArg (fun D : (ι → ℝ) →L[ℝ] Mode => D (Pi.single i 1)) (he _)
  exact congrFun (hfold A.toList) 0

private theorem partialTree_scalarReflection (c : Constants) (k : ι → Four) (u : ι → Mode)
    (n : ℕ) (t : ι → ℝ) :
    partialTree c k (scalarReflection ∘ u) n t = scalarReflection ∘ partialTree c k u n t := by
  induction n generalizing t with
  | zero =>
    funext X
    simp only [partialTree, Function.comp_apply, map_sum, scalarReflection_insertWave]
  | succ n ih =>
    have he :
        euler c ∘ partialTree c k (scalarReflection ∘ u) n =
          scalarReflection ∘ (euler c ∘ partialTree c k u n) :=
      funext fun t => by
        change euler c (partialTree c k (scalarReflection ∘ u) n t) = _
        rw [ih, euler_scalarReflection]
        rfl
    funext X
    simp only [partialTree, ih, he, coefficient_scalarReflection, Function.comp_apply, map_add, map_sum,
      scalarReflection_insertWave, scalarReflection_deDonder]

/-- The tree is even under reflection of every external scalar component. -/
theorem tree_scalarReflection (c : Constants) (k : ι → Four) (u : ι → Mode) :
    tree c k (scalarReflection ∘ u) = tree c k u := by
  unfold tree
  congr 1
  funext t
  simp only [Function.comp_apply, partialTree_scalarReflection, lagrangian_scalarReflection]

private def componentSign (i : Component) : ℝ :=
  if i = sc then -1 else 1

private theorem componentSign_nonzero (i : Component) : componentSign i ≠ 0 := by
  unfold componentSign
  split_ifs <;> norm_num

private theorem componentSign_basisMode (p : Space3) (i : Component) :
    componentSign i • basisMode p i = scalarReflection (basisMode p i) := by
  rcases i with a | a
  · simp [componentSign, sc, basisMode, scalarReflection_apply, spatialPolarization]
  · cases a
    simp [componentSign, sc, basisMode, scalarMode, scalarReflection_apply]

private theorem componentSign_pair (i : Spins 2) :
    (∏ a, componentSign (i a)) = if mixedPair i then -1 else 1 := by
  rw [Fin.prod_univ_two]
  by_cases h₀ : i 0 = sc <;> by_cases h₁ : i 1 = sc <;>
    norm_num [componentSign, mixedPair, h₀, h₁]

/-- The quartic coefficient between mixed and unmixed pairs vanishes, for all
external momenta. The result uses the scalar reflection of the full tree. -/
theorem treeEntry_mixed_to_unmixed (c : Constants) (p q : Shell 2) (i j : Spins 2)
    (hi : mixedPair i) (hj : ¬mixedPair j) :
    treeEntry c p q i j = 0 := by
  let k := signedLegs p q
  let u : PairIndex 2 2 → Mode :=
    Sum.elim (fun a => basisMode (p a) (i a)) (fun b => basisMode (q b) (j b))
  let d : PairIndex 2 2 → ℝ := Sum.elim (componentSign ∘ i) (componentSign ∘ j)
  have hd (a : PairIndex 2 2) : d a ≠ 0 := by
    cases a <;> apply componentSign_nonzero
  have hmode : (fun a => d a • u a) = scalarReflection ∘ u := by
    funext a
    cases a <;> apply componentSign_basisMode
  have hprod : (∏ a, d a) = -1 := by
    rw [Fintype.prod_sum_type]
    change (∏ a, componentSign (i a)) * (∏ b, componentSign (j b)) = -1
    calc
      _ = (if mixedPair i then (-1 : ℝ) else 1) * (if mixedPair j then (-1 : ℝ) else 1) :=
        congrArg₂ (· * ·) (componentSign_pair i) (componentSign_pair j)
      _ = _ := by rw [ite_eq_left hi, ite_eq_right hj, mul_one]
  have h := tree_diagonal c k u d hd
  rw [hmode, tree_scalarReflection, hprod, neg_one_smul] at h
  change tree c k u = 0
  have hz : (2 : ℝ) • tree c k u = 0 := by
    rw [two_smul, ← neg_add_cancel (tree c k u), ← h]
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem pairKernel_mixed_to_unmixed (A : CollisionData) (c : Constants) (adjusted : Bool)
    (p q : Shell 2) (i j : Spins 2) (hi : mixedPair i) (hj : ¬mixedPair j) :
    pairKernel A c adjusted p q i j = 0 := by
  have hs : ¬ allScalar i := by
    intro h
    rcases hi with hi | hi
    · exact hi.2 (h 1)
    · exact hi.1 (h 0)
  simp [pairKernel, hs, treeEntry_mixed_to_unmixed c p q i j hi hj]

/-- The two-particle odd scalar sector has one scalar and one graviton. -/
def mixedPairOccupation {n : ℕ} (i : Spins n) : Prop :=
  n = 2 ∧ (∏ a, componentSign (i a)) = -1

theorem mixedPairOccupation_two (i : Spins 2) : mixedPairOccupation i ↔ mixedPair i := by
  unfold mixedPairOccupation
  rw [componentSign_pair]
  by_cases h : mixedPair i <;> norm_num [h]

theorem mixedPairOccupation_perm {n : ℕ} (i : Spins n) (σ : Equiv.Perm (Fin n)) :
    mixedPairOccupation (i ∘ σ) ↔ mixedPairOccupation i := by
  unfold mixedPairOccupation
  rw [show (∏ a, componentSign ((i ∘ σ) a)) = ∏ a, componentSign (i a) from
    Equiv.prod_comp σ (fun a => componentSign (i a))]

theorem mixedPairOccupation_update_tt {n : ℕ} (i : Spins n) (a : Fin n) (b d : Axis) :
    mixedPairOccupation (Function.update i a (tt b d)) ↔
      mixedPairOccupation (Function.update i a (tt 0 0)) := by
  have hprod : (∏ l, componentSign (Function.update i a (tt b d) l)) =
      ∏ l, componentSign (Function.update i a (tt 0 0) l) := by
    apply Finset.prod_congr rfl
    intro l _
    by_cases hl : l = a
    · subst l
      simp [componentSign, sc, tt]
    · simp only [Function.update_of_ne hl]
  unfold mixedPairOccupation
  rw [hprod]

private theorem mixedPair_not_allScalar {i : Spins 2} (hi : mixedPair i) : ¬allScalar i := by
  intro h
  rcases hi with hi | hi
  · exact hi.2 (h 1)
  · exact hi.1 (h 0)

private theorem marked_false_mixed_zero (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (i : Spins 2) (j : Spins 3) (hi : mixedPair i) :
    marked A c false p q i j = 0 := by
  rw [marked_false]
  apply Finset.sum_eq_zero
  intro a _
  cases j a <;> simp [mixedPair_not_allScalar hi]

private theorem prescribed_false_mixed_left (A : CollisionData) (c : Constants)
    {s : ℕ} (hs : 2 ≤ s) (p : Shell 2) (q : Shell s) (i : Spins 2) (j : Spins s)
    (hi : mixedPair i) (hj : ¬mixedPairOccupation j) :
    prescribedBlock A c false 2 s p q i j = 0 := by
  rcases s with _ | _ | _ | _ | s
  · omega
  · omega
  · exact pairKernel_mixed_to_unmixed A c false p q i j hi
      (fun h => hj ((mixedPairOccupation_two j).2 h))
  · simpa only [prescribed_false] using marked_false_mixed_zero A c p q i j hi
  · rfl

/-- Every conserving auxiliary block preserves the mixed occupation
restriction when the two slots have the same spectators. -/
theorem prescribed_false_mixed_occupation (A : CollisionData) (c : Constants)
    {r s n : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (p : Shell r) (q : Shell s)
    (i : Spins r) (j : Spins s) (a : Spins n) (hP : total p = total q)
    (hne : ¬(mixedPairOccupation (Fin.append i a) ↔ mixedPairOccupation (Fin.append j a))) :
    prescribedBlock A c false r s p q i j = 0 := by
  cases n with
  | succ n =>
    exfalso
    apply hne
    have hri : r + (n + 1) ≠ 2 := by omega
    have hsj : s + (n + 1) ≠ 2 := by omega
    simp [mixedPairOccupation, hri, hsj]
  | zero =>
    simp only [Fin.append_right_nil _ _ rfl] at hne
    by_cases hi : mixedPairOccupation i
    · have hj : ¬mixedPairOccupation j := fun hj => hne (iff_of_true hi hj)
      have hr₂ := hi.1
      subst r
      exact prescribed_false_mixed_left A c hs p q i j ((mixedPairOccupation_two i).1 hi) hj
    · have hj : mixedPairOccupation j := by
        by_contra h
        exact hne (iff_of_false hi h)
      have hs₂ := hj.1
      subst s
      rw [prescribedBlock_adjoint A c false q p j i hP.symm,
        prescribed_false_mixed_left A c hr q p j i ((mixedPairOccupation_two j).1 hj) hi, map_zero]

end QG.Scalar.Scattering
