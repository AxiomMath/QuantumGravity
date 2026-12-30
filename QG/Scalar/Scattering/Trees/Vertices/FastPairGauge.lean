import QG.Scalar.Scattering.Trees.Vertices.FastPairVariation

/-! Gauge freedom of the *internal* pair fields at degree five.
Conservation is applied to the full complementary cubic current.
This permits a bounded representative at each tensor-pair pole. -/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel WardJet

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem pairGauge_symm (p b : Index → ℂ) (i j : Index) :
    flatGauge p b i j = flatGauge p b j i := by
  simp only [flatGauge, Matrix.of_apply]
  ring

private theorem pairGauge_contraction (p b : Index → ℂ) (J : CTensor)
    (hs : ∀ i j, J i j = J j i) (hJ : ∀ j, ∑ i, p i * J i j = 0) :
    ∑ i, ∑ j, J i j * flatGauge p b i j = 0 := by
  have h (j : Index) : ∑ i, J i j * (p i * b j) = 0 := by
    rw [show (∑ i, J i j * (p i * b j)) = (∑ i, p i * J i j) * b j from by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring, hJ, zero_mul]
  simp only [flatGauge, Matrix.of_apply, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm, show (∑ j, ∑ i, J i j * (p i * b j)) = 0 by simp only [h, Finset.sum_const_zero],
    zero_add]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact (Finset.sum_congr rfl (fun j _ => by rw [hs i j, mul_comm (b i)])).trans (h i)

private theorem fiveGauge_step (c : Constants) (k : ι → Four)
    (hcard : Fintype.card ι = 5) (hzero : ∑ a, k a = 0)
    (U : Finset ι → Mode) (hU₀ : U ∅ = 0)
    (hs : ∀ A i j, (U A).1 i j = (U A).1 j i)
    (hE : ∀ B : Finset ι, B.card ≤ 2 → wardEuler c k U B = 0)
    (A : Finset ι) (hA : A.card = 2) (b : Index → ℂ) :
    treeDensityAtTop c k (Function.update U A (U A + (flatGauge (derivativeMultiplier k A) b, 0))) =
      treeDensityAtTop c k U := by
  let C := Finset.univ \ A
  have hc : C.card = 3 := by
    simp only [C, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hcard, hA]
  have ha : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨l,hl⟩ := ha.exists_mem
  have hJ := jetEulerAt_conserved_of_proper_stationary c k U hU₀ hs C l
    (by simp [C, hl]) (fun B hB => hE B (by have := Finset.card_lt_card hB; omega))
  have hp (i : Index) : derivativeMultiplier k A i = -derivativeMultiplier k C i := by
    have ht : ∑ l ∈ A, k l = -∑ l ∈ C, k l :=
      eq_neg_of_add_eq_zero_left ((add_comm _ _).trans
        ((Finset.sum_sdiff (Finset.subset_univ A)).trans hzero))
    simp only [derivativeMultiplier, ht, minkowski, Prod.fst_neg, Prod.snd_neg, inner_neg_left]
    push_cast
    ring
  apply sub_eq_zero.mp
  rw [treeDensity_metric_variation c k hzero U A ha _ hU₀ hs (pairGauge_symm _ _)]
  apply pairGauge_contraction _ _ _ (jetEulerAt_metric_symm c k U hU₀ hs C)
  intro j
  simp only [hp, neg_mul, Finset.sum_neg_distrib, hJ, neg_zero]

omit [Fintype ι] in
private theorem pairGauge_stationary (c : Constants) (k : ι → Four)
    (U V : Finset ι → Mode) (hU : U ∅ = 0)
    (hE : ∀ B : Finset ι, B.card ≤ 2 → wardEuler c k U B = 0)
    (hoff : ∀ A : Finset ι, A.card < 2 → V A = U A)
    (hon : ∀ A : Finset ι, A.card = 2 →
      ∃ b, V A = U A + (flatGauge (derivativeMultiplier k A) b, 0)) :
    ∀ B : Finset ι, B.card ≤ 2 → wardEuler c k V B = 0 := by
  intro B hB
  rcases B.eq_empty_or_nonempty with rfl | hn
  · exact wardEuler_empty c k V
  obtain ⟨b, hb⟩ : ∃ b, V B = U B + (flatGauge (derivativeMultiplier k B) b, 0) := by
    rcases hB.eq_or_lt with he | hlt
    · exact hon B he
    · refine ⟨0, ?_⟩
      rw [hoff B hlt, show flatGauge (derivativeMultiplier k B) 0 = 0 by
        ext i j; simp [flatGauge]]
      exact (add_zero (U B)).symm
  have ht : TopDelta B V U (flatGauge (derivativeMultiplier k B) b, 0) :=
    ⟨fun A h => hoff A ((Finset.card_lt_card h).trans_le hB), hb⟩
  exact (jetEulerAt_topDelta_symbol c k B hn V U hU _ ht (pairGauge_symm _ _)).2.trans
    (by rw [linearEulerSymbol_gauge, add_zero]; exact hE B hB)

/-- Any independent gauge choices on the pair slots give the same
five-leg amplitude, provided the external labels solve the free equations. -/
theorem five_tree_eq_gauged_density (c : Constants) (k : ι → Four) (u : ι → Mode)
    (hcard : Fintype.card ι = 5) (hzero : ∑ a, k a = 0)
    (hs : ∀ a i j, (u a).1 i j = (u a).1 j i)
    (hfree : ∀ a, wardEuler c k (jetSeed u) {a} = 0)
    (hpair : ∀ A : Finset ι, A.card = 2 → squareMass k A ≠ 0)
    (V : Finset ι → Mode)
    (hoff : ∀ A : Finset ι, A.card ≠ 2 → V A = jetSeed u A)
    (hon : ∀ A : Finset ι, A.card = 2 →
      ∃ b, V A = wardPartial c k u 1 A + (flatGauge (derivativeMultiplier k A) b, 0)) :
    tree c k u = treeDensityAtTop c k V := by
  let U := wardPartial c k u 1
  have hU₀ : U ∅ = 0 := wardPartial_momentum_zero c k u 1
  have hE (B : Finset ι) (hB : B.card ≤ 2) : wardEuler c k U B = 0 :=
    wardPartial_stationary c k u hs hfree 1 (by omega) (fun A h h' => hpair A (by omega)) B hB
  let G (S : Finset (Finset ι)) (A : Finset ι) := if A ∈ S then V A else U A
  have hg (S : Finset (Finset ι)) (A : Finset ι) (ha : A.card ≠ 2) : G S A = U A := by
    have he : V A = U A := by
      rw [hoff A ha]
      simp only [U, jetPartialTree, ite_eq_right ha, add_zero]
    simp [G, he]
  have hpair' (S : Finset (Finset ι)) (A : Finset ι) (ha : A.card = 2) :
      ∃ b, G S A = U A + (flatGauge (derivativeMultiplier k A) b, 0) := by
    by_cases hm : A ∈ S
    · rw [show G S A = V A from ite_eq_left hm]
      exact hon A ha
    refine ⟨0, ?_⟩
    rw [show G S A = U A from ite_eq_right hm, show flatGauge (derivativeMultiplier k A) 0 = 0 by
      ext i j; simp [flatGauge]]
    exact (add_zero (U A)).symm
  have hsym (S : Finset (Finset ι)) (A : Finset ι) (i j : Index) :
      (G S A).1 i j = (G S A).1 j i := by
    have hu : (U A).1 i j = (U A).1 j i := wardPartial_symm c k u hs 1 A i j
    by_cases ha : A.card = 2
    · obtain ⟨b,hb⟩ := hpair' S A ha
      simp only [hb, Prod.fst_add, Matrix.add_apply, hu, pairGauge_symm _ _ i j]
    · rwa [hg S A ha]
  have hchange (S : Finset (Finset ι)) : treeDensityAtTop c k (G S) = treeDensityAtTop c k U := by
    induction S using Finset.induction_on with
    | empty => simp [G]
    | @insert A S ha ih =>
      have he : G (insert A S) = Function.update (G S) A (V A) := by
        funext B
        by_cases h : B = A
        · subst B; simp [G]
        · simp [G, h]
      rw [he]
      by_cases hA : A.card = 2
      · obtain ⟨b,hb⟩ := hon A hA
        have heA : G S A = U A := ite_eq_right ha
        change V A = U A + _ at hb
        rw [← heA] at hb
        rw [hb, fiveGauge_step c k hcard hzero (G S) ((hg S ∅ (by simp)).trans hU₀)
          (hsym S) (pairGauge_stationary c k U (G S) hU₀ hE
            (fun B h => hg S B h.ne) (hpair' S)) A hA b, ih]
      · have heA : V A = G S A := by
          rw [hg S A hA, hoff A hA]
          simp only [U, jetPartialTree, ite_eq_right hA, add_zero]
        rwa [heA, Function.update_eq_self]
  rw [five_tree_eq_pair_density c k u hcard hzero hs hfree hpair]
  have hall : G Finset.univ = V := by funext A; simp [G]
  exact ((congrArg (treeDensityAtTop c k) hall.symm).trans (hchange _)).symm

end QG.Scalar.Scattering
