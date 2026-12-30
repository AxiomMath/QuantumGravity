import QG.Scalar.Scattering.Trees.Vertices.WardHigherTree
import QG.Scalar.Scattering.PhaseSpace.PairBoostedPole

/-! Uniform screen transport for the five-leg marked tree. -/

noncomputable section
open scoped Classical InnerProductSpace Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel Boson

local notation "I₅" => PairIndex 2 3

private theorem covariantScreen_add' {k : Four} {S T : CTensor}
    (hS : CovariantScreen k S) (hT : CovariantScreen k T) : CovariantScreen k (S + T) := by
  refine ⟨fun i j => by simp only [Matrix.add_apply, hS.1 i j, hT.1 i j], ?_, fun j => ?_⟩
  · simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, hS.2.1, hT.2.1, add_zero]
  · simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, hS.2.2 j, hT.2.2 j, add_zero]

private theorem covariantScreen_sub' {k : Four} {S T : CTensor}
    (hS : CovariantScreen k S) (hT : CovariantScreen k T) : CovariantScreen k (S - T) := by
  refine ⟨fun i j => by simp only [Matrix.sub_apply, hS.1 i j, hT.1 i j], ?_, fun j => ?_⟩
  · simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, hS.2.1, hT.2.1, sub_zero]
  · simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, hS.2.2 j, hT.2.2 j, sub_zero]

private theorem at4_neg' (p : Four) (i : Index) : at4 (-p) i = -at4 p i := by
  refine Fin.cases ?_ (fun a => ?_) i <;> simp [at4]

private theorem covariantScreen_neg' {k : Four} {T : CTensor} (h : CovariantScreen k T) :
    CovariantScreen (-k) T := by
  refine ⟨h.1, h.2.1, fun j => ?_⟩
  simp only [at4_neg', Complex.ofReal_neg, neg_mul, Finset.sum_neg_distrib, h.2.2 j, neg_zero]

private theorem gaugeTensor_neg_neg (k : Four) (g : Index → ℂ) :
    gaugeTensor (-k) (-g) = gaugeTensor k g := by
  have hm (i : Index) : nullCovector (-k) i = -nullCovector k i := by
    simp [nullCovector, minkowski, neg_mul, add_comm]
  ext i j
  simp only [gaugeTensor, Matrix.of_apply, hm, Pi.neg_apply, neg_mul_neg]

private theorem basisMode_covariantScreen {k : Space3} (hk : k ≠ 0) (a : Component) :
    CovariantScreen (nullVec k) (basisMode k a).1 := by
  cases a with
  | inr u => simp [basisMode, scalarMode, CovariantScreen]
  | inl ab =>
    obtain ⟨a, b⟩ := ab
    let R := TTproject k (symmetricBasis a b)
    have hR := ttBasis_real_screen hk a b
    have hs (i j : Axis) : R i j = R j i := by simpa only [R, ttBasis_apply] using hR.1 i j
    have ht : ∑ i, R i i = 0 := by simpa only [R, ttBasis_apply] using hR.2.1
    have hp (j : Axis) : ∑ i, k i * R i j = 0 := by simpa only [R, ttBasis_apply] using hR.2.2 j
    change CovariantScreen (nullVec k) (spatialPolarization R).1
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
      all_goals simp [spatialPolarization, hs]
    · rw [Fin.sum_univ_succ]
      simp only [spatialPolarization, Matrix.of_apply, Fin.cases_zero, Pi.zero_apply, ite_true,
        mul_zero, zero_add, Fin.succ_ne_zero, ite_false, Fin.cases_succ, one_mul,
        ← Complex.ofReal_sum, ht, Complex.ofReal_zero]
    · intro j
      rw [Fin.sum_univ_succ]
      refine Fin.cases ?_ (fun b => ?_) j
      · simp [spatialPolarization]
      · simp only [spatialPolarization, Matrix.of_apply, Fin.cases_zero, Pi.zero_apply, mul_zero,
          zero_add, at4, nullVec, Fin.cases_succ, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
          hp, Complex.ofReal_zero]

private theorem tree_remove_screen_gauges {c : Constants}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (k : ι → Four) (hcard : 3 ≤ Fintype.card ι) (hnull : ∀ a, minkowski (k a) (k a) = 0) (hsum : ∑ a, k a = 0)
    (hmass : ∀ X : Finset ι, 2 ≤ X.card → X.card + 2 ≤ Fintype.card ι → squareMass k X ≠ 0)
    (u : ι → Mode) (g : ι → Index → ℂ)
    (hu : ∀ a, CovariantScreen (k a) (u a).1)
    (hg : ∀ a, ∑ i : Index, (at4 (k a) i : ℂ) * g a i = 0) :
    tree c k (fun a => u a + (gaugeTensor (k a) (g a), 0)) = tree c k u := by
  let G (a : ι) : Mode := (gaugeTensor (k a) (g a), 0)
  let v (S : Finset ι) (a : ι) : Mode := if a ∈ S then u a + G a else u a
  have hG (a : ι) : CovariantScreen (k a) (G a).1 :=
    gaugeTensor_covariantScreen (k a) (hnull a) (g a) (hg a)
  have hv (S : Finset ι) (a : ι) : CovariantScreen (k a) (v S a).1 := by
    by_cases ha : a ∈ S
    · simpa only [v, ite_eq_left ha, Prod.fst_add] using covariantScreen_add' (hu a) (hG a)
    · simpa only [v, ite_eq_right ha] using hu a
  obtain ⟨L, hL⟩ := tree_multilinear c k
  have htree (S : Finset ι) : tree c k (v S) = tree c k u := by
    induction S using Finset.induction_on with
    | empty => simp only [v, Finset.notMem_empty, ite_false]
    | @insert a S ha ih =>
      have he₁ : v (insert a S) = Function.update (v S) a (u a + G a) := by
        funext b
        by_cases h : b = a
        · subst b
          simp [v, Function.update_self]
        · simp [v, Finset.mem_insert, h]
      have he₂ : Function.update (v S) a (u a) = v S := by
        have he : v S a = u a := by simp [v, ha]
        rw [← he, Function.update_eq_self]
      have hz : tree c k (Function.update (v S) a (G a)) = 0 :=
        tree_screen_pureGauge c k (v S) hcard hnull hsum hmass (hv S) a (g a)
      rw [he₁, hL, L.map_update_add, he₂, ← hL, ← hL, hz, add_zero, ih]
  simpa only [v, Finset.mem_univ, ite_true, G] using htree Finset.univ

private theorem signed_null {r s : ℕ} (p : Shell r) (q : Shell s) (a : PairIndex r s) :
    minkowski (signedLegs p q a) (signedLegs p q a) = 0 := by
  cases a with
  | inl a => exact minkowski_null_self _
  | inr a =>
    change minkowski (-nullVec (q a)) (-nullVec (q a)) = 0
    have hn (x : Four) : minkowski (-x) (-x) = minkowski x x := by simp [minkowski]
    rw [hn, minkowski_null_self]

/-- Exact all-arity screen comparison under any Lorentz map on the regular,
conserving shell. The coefficients are bounded independently of the boost. -/
theorem tree_lorentz_screen_expansion (c : Constants) (A : Lorentz)
    {r s : ℕ} (hcard : 3 ≤ r + s)
    (pL : Shell r) (qL : Shell s) (i : Spins r) (j : Spins s)
    (hpL : ∀ l, pL l ≠ 0) (hqL : ∀ l, qL l ≠ 0)
    (hcon : total pL = total qL) :
    let p : Shell r := momentumMap A ∘ pL
    let q : Shell s := momentumMap A ∘ qL
    (∀ X : Finset (PairIndex r s), 2 ≤ X.card → X.card + 2 ≤ r + s → squareMass (signedLegs p q) X ≠ 0) →
    ∃ (w : Fin r → Component → ℝ) (v : Fin s → Component → ℝ),
      (∀ l t, |w l t| ≤ 972) ∧ (∀ l t, |v l t| ≤ 972) ∧
      treeEntry c pL qL i j =
        ∑ i' : Spins r, ∑ j' : Spins s,
          ((∏ l, v l (j' l) : ℝ) : ℂ) * treeEntry c p q i' j' * ((∏ l, w l (i' l) : ℝ) : ℂ) := by
  intro p q hmass
  let k := signedLegs p q
  let kL := signedLegs pL qL
  let β : PairIndex r s → Component := Sum.elim i j
  let p' : PairIndex r s → Space3 := Sum.elim p q
  let pL' : PairIndex r s → Space3 := Sum.elim pL qL
  let uL : PairIndex r s → Mode := Sum.elim (fun l => basisMode (pL l) (i l)) (fun l => basisMode (qL l) (j l))
  have hL (l : PairIndex r s) : pL' l ≠ 0 := by
    cases l with
    | inl l => exact hpL l
    | inr l => exact hqL l
  have hmomentum (l : PairIndex r s) : momentumMap A (pL' l) = p' l := by
    cases l <;> rfl
  have hcov (l : PairIndex r s) : A.L (kL l) = k l := by
    cases l with
    | inl l => exact (momentum_null A (pL l))
    | inr l =>
      change A.L (-nullVec (qL l)) = -nullVec (q l)
      rw [map_neg]
      exact congrArg Neg.neg (momentum_null A (qL l))
  have hscreenL (l : PairIndex r s) : CovariantScreen (kL l) (uL l).1 := by
    cases l with
    | inl l => exact basisMode_covariantScreen (hL (.inl l)) (i l)
    | inr l => exact covariantScreen_neg' (basisMode_covariantScreen (hL (.inr l)) (j l))
  have hslots (l : PairIndex r s) : ∃ (w : Component → ℝ) (g : Index → ℂ),
      (∀ t, |w t| ≤ 972) ∧ (∑ s : Index, (at4 (k l) s : ℂ) * g s) = 0 ∧
        lorentzMode A (uL l) = (∑ t, w t • basisMode (p' l) t) + (gaugeTensor (k l) g, 0) := by
    obtain ⟨w, g, hbound, hg, he⟩ := lorentzMode_basisMode_decompose A (hL l) (β l)
    rw [hmomentum] at hg he
    cases l with
    | inl l =>
      refine ⟨w, g, hbound, hg, ?_⟩
      change lorentzMode A (basisMode (pL l) (i l)) =
        (∑ t, (w t : ℂ) • basisMode (p l) t) + (gaugeTensor (nullVec (p l)) g, 0) at he
      change lorentzMode A (basisMode (pL l) (i l)) =
        (∑ t, w t • basisMode (p l) t) + (gaugeTensor (nullVec (p l)) g, 0)
      simpa only [← Complex.coe_algebraMap, algebraMap_smul] using he
    | inr l =>
      refine ⟨w, -g, hbound, ?_, ?_⟩
      · change (∑ s : Index, (at4 (-nullVec (q l)) s : ℂ) * (-g) s) = 0
        change (∑ s : Index, (at4 (nullVec (q l)) s : ℂ) * g s) = 0 at hg
        simpa only [at4_neg', Complex.ofReal_neg, Pi.neg_apply, neg_mul_neg] using hg
      · change lorentzMode A (basisMode (qL l) (j l)) =
          (∑ t, w t • basisMode (q l) t) + (gaugeTensor (-nullVec (q l)) (-g), 0)
        change lorentzMode A (basisMode (qL l) (j l)) =
          (∑ t, (w t : ℂ) • basisMode (q l) t) + (gaugeTensor (nullVec (q l)) g, 0) at he
        rw [gaugeTensor_neg_neg]
        simpa only [← Complex.coe_algebraMap, algebraMap_smul] using he
  choose w g hweight hg he using hslots
  let v (l : PairIndex r s) : Mode := ∑ t, w l t • basisMode (p' l) t
  have hv (l : PairIndex r s) : CovariantScreen (k l) (v l).1 := by
    have ht : CovariantScreen (k l) (lorentzMode A (uL l)).1 := by
      rw [← hcov l]
      exact lorentz_covariantScreen A (kL l) (hscreenL l)
    have hG := gaugeTensor_covariantScreen (k l) (signed_null p q l) _ (hg l)
    have heq : (v l).1 = (lorentzMode A (uL l)).1 - gaugeTensor (k l) (g l) :=
      eq_sub_iff_add_eq.mpr (congrArg Prod.fst (he l)).symm
    rw [heq]
    exact covariantScreen_sub' ht hG
  have hsum : ∑ l, k l = 0 := by
    rw [← funext hcov, ← map_sum A.L, signedLegs_sum_eq, hcon, sub_self, map_zero]
  have hcard' : Fintype.card (PairIndex r s) = r + s := by simp [PairIndex]
  have htree := tree_remove_screen_gauges (c := c) k (by simpa only [hcard'] using hcard)
    (signed_null p q) hsum (fun X hX hX' => hmass X hX (by simpa only [hcard'] using hX')) v g hv hg
  refine ⟨fun l => w (.inl l), fun l => w (.inr l), fun l => hweight (.inl l), fun l => hweight (.inr l), ?_⟩
  calc
    treeEntry c pL qL i j = tree c k (fun l => lorentzMode A (uL l)) := by
      rw [← funext hcov]
      exact (tree_lorentz A c kL uL).symm
    _ = tree c k (fun l => v l + (gaugeTensor (k l) (g l), 0)) := by rw [funext he]
    _ = tree c k v := htree
    _ = _ := by
      have hmode : v = Sum.elim (fun l => ∑ t, w (.inl l) t • basisMode (p l) t)
          (fun l => ∑ t, w (.inr l) t • basisMode (q l) t) := by
        funext l
        cases l <;> rfl
      rw [hmode]
      exact tree_spin_expansion c p q _ _


/-- Exact five-leg screen comparison under any Lorentz map on the regular,
conserving shell. The coefficients are bounded independently of the boost. -/
theorem marked_tree_lorentz_expansion (c : Constants) (A : Lorentz)
    (pL : Shell 2) (qL : Shell 3) (i : Spins 2) (j : Spins 3)
    (hpL : ∀ l, pL l ≠ 0) (hqL : ∀ l, qL l ≠ 0)
    (hcon : total pL = total qL) :
    let p : Shell 2 := momentumMap A ∘ pL
    let q : Shell 3 := momentumMap A ∘ qL
    (∀ X : Finset I₅, X.card = 2 → squareMass (signedLegs p q) X ≠ 0) →
    ∃ (w : Fin 2 → Component → ℝ) (v : Fin 3 → Component → ℝ),
      (∀ l t, |w l t| ≤ 972) ∧ (∀ l t, |v l t| ≤ 972) ∧
      treeEntry c pL qL i j =
        ∑ i' : Spins 2, ∑ j' : Spins 3,
          ((∏ l, v l (j' l) : ℝ) : ℂ) * treeEntry c p q i' j' * ((∏ l, w l (i' l) : ℝ) : ℂ) := by
  intro p q hmass
  refine tree_lorentz_screen_expansion c A (by decide) pL qL i j hpL hqL hcon ?_
  intro X hX hX'
  by_cases h : X.card = 2
  · exact hmass X h
  let Y := Finset.univ \ X
  have hY : Y.card = 2 := by
    dsimp only [Y]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ,
      show Fintype.card (PairIndex 2 3) = 5 by decide]
    omega
  let k := signedLegs p q
  have hcon' : total p = total q := by
    simp only [p, q, total, Function.comp_apply, ← momentum_null, ← map_sum A.L]
    exact congrArg A.L hcon
  have hsum : ∑ a, k a = 0 := by simp only [k, signedLegs_sum_eq, hcon', sub_self]
  have he := Finset.sum_sdiff (Finset.subset_univ X) (f := k)
  rw [hsum] at he
  have htot : (∑ a ∈ Y, k a) = -(∑ a ∈ X, k a) := eq_neg_of_add_eq_zero_left he
  have hm (z : Four) : minkowski (-z) (-z) = minkowski z z := by simp [minkowski]
  have hz := hmass Y hY
  change squareMass k Y ≠ 0 at hz
  rwa [squareMass, htot, hm, ← squareMass] at hz


/-- The signed external spin modes obey the screens on every nonzero leg. -/
theorem signed_basisMode_covariantScreen (p : Shell 2) (q : Shell 3)
    (i : Spins 2) (j : Spins 3) (hp : ∀ l, p l ≠ 0) (hq : ∀ l, q l ≠ 0) (a : I₅) :
    CovariantScreen (signedLegs p q a)
      (Sum.elim (fun l => basisMode (p l) (i l)) (fun l => basisMode (q l) (j l)) a).1 := by
  cases a with
  | inl l => exact basisMode_covariantScreen (hp l) (i l)
  | inr l => exact covariantScreen_neg' (basisMode_covariantScreen (hq l) (j l))

theorem signedLegs_null_on_pairTriple (p : Shell 2) (q : Shell 3) (a : I₅) :
    minkowski (signedLegs p q a) (signedLegs p q a) = 0 := signed_null p q a

end QG.Scalar.Scattering
