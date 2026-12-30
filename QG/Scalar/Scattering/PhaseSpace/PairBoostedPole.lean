import QG.Scalar.Scattering.Trees.Vertices.TreeScreenCoefficients
import QG.Scalar.Scattering.Collision.Occupation.PairEnergySchur
import QG.Scalar.Scattering.Trees.Vertices.TreeExpansion
import QG.Scalar.Scattering.Trees.Vertices.TreeLorentz

/-! Transfer of the weighted four-leg pole estimate to every boosted pair fibre. -/

noncomputable section
open scoped Classical InnerProductSpace Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel Boson

local notation "I₄" => PairIndex 2 2

/-- The four-leg external Ward cancellation of Volume I, `sp:I:action-data`, stated for the
exact canonical tree on its regular conserving locus. -/
def FourLegTreeWard (c : Constants) : Prop :=
  ∀ (k : I₄ → Four) (u : I₄ → Mode),
    (∀ a, minkowski (k a) (k a) = 0) →
    (∑ a, k a) = 0 →
    (∀ X : Finset I₄, X.card = 2 → squareMass k X ≠ 0) →
    (∀ a, CovariantScreen (k a) (u a).1) →
    ∀ (a : I₄) (g : Index → ℂ),
      (∑ i : Index, (at4 (k a) i : ℂ) * g i) = 0 →
      tree c k (Function.update u a (gaugeTensor (k a) g, 0)) = 0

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

private theorem tree_remove_gauges {c : Constants} (hward : FourLegTreeWard c)
    (k : I₄ → Four) (hnull : ∀ a, minkowski (k a) (k a) = 0) (hsum : ∑ a, k a = 0)
    (hmass : ∀ X : Finset I₄, X.card = 2 → squareMass k X ≠ 0)
    (u : I₄ → Mode) (g : I₄ → Index → ℂ)
    (hu : ∀ a, CovariantScreen (k a) (u a).1)
    (hg : ∀ a, ∑ i : Index, (at4 (k a) i : ℂ) * g a i = 0) :
    tree c k (fun a => u a + (gaugeTensor (k a) (g a), 0)) = tree c k u := by
  let G (a : I₄) : Mode := (gaugeTensor (k a) (g a), 0)
  let v (S : Finset I₄) (a : I₄) : Mode := if a ∈ S then u a + G a else u a
  have hG (a : I₄) : CovariantScreen (k a) (G a).1 :=
    gaugeTensor_covariantScreen (k a) (hnull a) (g a) (hg a)
  have hv (S : Finset I₄) (a : I₄) : CovariantScreen (k a) (v S a).1 := by
    by_cases ha : a ∈ S
    · simpa only [v, ite_eq_left ha, Prod.fst_add] using covariantScreen_add' (hu a) (hG a)
    · simpa only [v, ite_eq_right ha] using hu a
  obtain ⟨L, hL⟩ := tree_multilinear c k
  have htree (S : Finset I₄) : tree c k (v S) = tree c k u := by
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
        hward k (v S) hnull hsum hmass (hv S) a (g a) (hg a)
      rw [he₁, hL, L.map_update_add, he₂, ← hL, ← hL, hz, add_zero, ih]
  simpa only [v, Finset.mem_univ, ite_true, G] using htree Finset.univ

private theorem signed_null (p q : Shell 2) (a : I₄) :
    minkowski (signedLegs p q a) (signedLegs p q a) = 0 := by
  cases a with
  | inl a => exact minkowski_null_self _
  | inr a =>
    change minkowski (-nullVec (q a)) (-nullVec (q a)) = 0
    have hn (x : Four) : minkowski (-x) (-x) = minkowski x x := by simp [minkowski]
    rw [hn, minkowski_null_self]

private theorem rest_pair_pole_positive {P : Four} (hP : P ∈ futureCone) (a b : Angle)
    (hd : 0 < pairFraction a b) : (opposite (invariantMass P) a.val,
      opposite (invariantMass P) b.val) ∈ treeRegular 2 2 :=
  opposite_regular (invariantMass P) (invariantMass_pos_of_future P hP) a b hd

private theorem restMomentum_boostedPair {P : Four} (hP : P ∈ futureCone) (a : Angle) (l : Fin 2) :
    momentumMap (inverseBoost (pairBoost P hP)) (boostedRestPair P a l) =
      opposite (invariantMass P) a.val l :=
  momentum_inverse (pairBoost P hP) _

private theorem treeEntry_boosted_expansion {c : Constants} (hward : FourLegTreeWard c)
    {P : Four} (hP : P ∈ futureCone) (a b : Angle) (i j : Spins 2) (hd : 0 < pairFraction a b) :
    let p := opposite (invariantMass P) a.val
    let q := opposite (invariantMass P) b.val
    ∃ (w v : Fin 2 → Component → ℝ),
      (∀ l t, |w l t| ≤ 972) ∧ (∀ l t, |v l t| ≤ 972) ∧
      treeEntry c (boostedRestPair P a) (boostedRestPair P b) i j =
        ∑ i' : Spins 2, ∑ j' : Spins 2,
          ((∏ l, v l (j' l) : ℝ) : ℂ) * treeEntry c p q i' j' * ((∏ l, w l (i' l) : ℝ) : ℂ) := by
  let m := invariantMass P
  let p := opposite m a.val
  let q := opposite m b.val
  let pL := boostedRestPair P a
  let qL := boostedRestPair P b
  let B := pairBoost P hP
  let A := inverseBoost B
  let k := signedLegs p q
  let kL := signedLegs pL qL
  let β : I₄ → Component := Sum.elim i j
  let r : I₄ → Space3 := Sum.elim p q
  let rL : I₄ → Space3 := Sum.elim pL qL
  let uL : I₄ → Mode := Sum.elim (fun l => basisMode (pL l) (i l)) (fun l => basisMode (qL l) (j l))
  have hreg : (p, q) ∈ treeRegular 2 2 := rest_pair_pole_positive hP a b hd
  have hL (l : I₄) : rL l ≠ 0 := by
    cases l with
    | inl l => exact momentum_ne_zero B (hreg.1.1 l)
    | inr l => exact momentum_ne_zero B (hreg.2.1.1 l)
  have hmomentum (l : I₄) : momentumMap A (rL l) = r l := by
    cases l with
    | inl l => exact restMomentum_boostedPair hP a l
    | inr l => exact restMomentum_boostedPair hP b l
  have hcov (l : I₄) : A.L (kL l) = k l := by
    cases l with
    | inl l =>
      change A.L (nullVec (pL l)) = nullVec (p l)
      rw [momentum_null, restMomentum_boostedPair hP a l]
    | inr l =>
      change A.L (-nullVec (qL l)) = -nullVec (q l)
      rw [map_neg, momentum_null, restMomentum_boostedPair hP b l]
  have hscreenL (l : I₄) : CovariantScreen (kL l) (uL l).1 := by
    cases l with
    | inl l => exact basisMode_covariantScreen (hL (.inl l)) (i l)
    | inr l => exact covariantScreen_neg' (basisMode_covariantScreen (hL (.inr l)) (j l))
  have hslots (l : I₄) : ∃ (w : Component → ℝ) (g : Index → ℂ),
      (∀ t, |w t| ≤ 972) ∧ (∑ s : Index, (at4 (k l) s : ℂ) * g s) = 0 ∧
        lorentzMode A (uL l) = (∑ t, w t • basisMode (r l) t) + (gaugeTensor (k l) g, 0) := by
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
  let v (l : I₄) : Mode := ∑ t, w l t • basisMode (r l) t
  have hv (l : I₄) : CovariantScreen (k l) (v l).1 := by
    have ht : CovariantScreen (k l) (lorentzMode A (uL l)).1 := by
      rw [← hcov l]
      exact lorentz_covariantScreen A (kL l) (hscreenL l)
    have hG := gaugeTensor_covariantScreen (k l) (signed_null p q l) _ (hg l)
    have heq : (v l).1 = (lorentzMode A (uL l)).1 - gaugeTensor (k l) (g l) :=
      eq_sub_iff_add_eq.mpr (congrArg Prod.fst (he l)).symm
    rw [heq]
    exact covariantScreen_sub' ht hG
  have hsum : ∑ l, k l = 0 := by
    rw [signedLegs_sum_eq, opposite_total m (invariantMass_pos_of_future P hP) a,
      opposite_total m (invariantMass_pos_of_future P hP) b, sub_self]
  have hmass (X : Finset I₄) (hX : X.card = 2) : squareMass k X ≠ 0 := by
    apply hreg.2.2
    simp [internal, PairIndex, hX]
  have htree := tree_remove_gauges hward k (signed_null p q) hsum hmass v g hv hg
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

private theorem norm_spin_weight_le (w : Fin 2 → Component → ℝ)
    (hw : ∀ l t, |w l t| ≤ 972) (i : Spins 2) :
    ‖((∏ l, w l (i l) : ℝ) : ℂ)‖ ≤ (972 : ℝ) ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, Fin.prod_univ_two, abs_mul, pow_two]
  exact mul_le_mul (hw 0 _) (hw 1 _) (abs_nonneg _) (by norm_num)

/-- The exact weighted tree hypothesis of the energy-normalized pair Schur
estimate, uniformly on all future timelike totals. The single remaining
analytic premise is the canonical four-leg Ward cancellation. -/
theorem pair_tree_boosted_pole (c : Constants) (hward : FourLegTreeWard c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P ∈ futureCone, ∀ (a b : Angle) (i j : Spins 2),
      pairFraction a b * ‖treeEntry c (boostedRestPair P a) (boostedRestPair P b) i j‖ ≤
        C * (c.G * invariantMass P ^ 2 / c.hbar) := by
  obtain ⟨C₀, hC₀, hrest⟩ := pair_tree_uniform c
  let B : ℝ := (972 : ℝ) ^ 2
  let N : ℝ := Fintype.card (Spins 2)
  let C := N ^ 2 * B ^ 2 * C₀ * (c.hbar / c.G)
  have hC : 0 ≤ C := by dsimp [C]; positivity [c.quantum, c.gravity]
  refine ⟨C, hC, fun P hP a b i j => ?_⟩
  let m := invariantMass P
  let d := pairFraction a b
  have hm : 0 < m := invariantMass_pos_of_future P hP
  have hd : 0 ≤ d := (angle_fraction a b).2.1
  have hscale : 0 ≤ c.G * m ^ 2 / c.hbar := by positivity [c.quantum, c.gravity]
  rcases hd.eq_or_lt with hz | hpos
  · change d * _ ≤ _
    rw [← hz, zero_mul]
    exact mul_nonneg hC hscale
  obtain ⟨w, v, hw, hv, he⟩ := treeEntry_boosted_expansion hward hP a b i j hpos
  let T (i' j' : Spins 2) :=
    ((∏ l, v l (j' l) : ℝ) : ℂ) *
      treeEntry c (opposite m a.val) (opposite m b.val) i' j' * ((∏ l, w l (i' l) : ℝ) : ℂ)
  have hb (i' j' : Spins 2) : d * ‖T i' j'‖ ≤ B ^ 2 * (m ^ 2 * C₀) := by
    have ht : d * ‖treeEntry c (opposite m a.val) (opposite m b.val) i' j'‖ ≤ m ^ 2 * C₀ :=
      hrest m hm a b i' j'
    calc
      _ = ‖((∏ l, v l (j' l) : ℝ) : ℂ)‖ *
          (d * ‖treeEntry c (opposite m a.val) (opposite m b.val) i' j'‖) *
          ‖((∏ l, w l (i' l) : ℝ) : ℂ)‖ := by simp only [T, norm_mul]; ring
      _ ≤ B * (m ^ 2 * C₀) * B := by
        gcongr
        · exact norm_spin_weight_le v hv j'
        · exact norm_spin_weight_le w hw i'
      _ = _ := by ring
  calc
    pairFraction a b * ‖treeEntry c (boostedRestPair P a) (boostedRestPair P b) i j‖ =
        d * ‖∑ i' : Spins 2, ∑ j' : Spins 2, T i' j'‖ := by rw [he]
    _ ≤ ∑ i' : Spins 2, ∑ j' : Spins 2, d * ‖T i' j'‖ := by
      simp only [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hd
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' _ => norm_sum_le _ _)
    _ ≤ ∑ i' : Spins 2, ∑ j' : Spins 2, B ^ 2 * (m ^ 2 * C₀) :=
      Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun j' _ => hb i' j'
    _ = C * (c.G * invariantMass P ^ 2 / c.hbar) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change N * (N * (B ^ 2 * (m ^ 2 * C₀))) = C * (c.G * m ^ 2 / c.hbar)
      dsimp only [C]
      field_simp [c.gravity.ne', c.quantum.ne']

theorem pairFibreSchurBound_energyNormalized_of_Ward (A : CollisionData) (c : Constants)
    (hward : FourLegTreeWard c) (adjusted : Bool) (D : ℝ) :
    PairFibreSchurBound (pairEnergyNormalizedKernel (pairKernel A c adjusted)) D := by
  obtain ⟨C, hC, htree⟩ := pair_tree_boosted_pole c hward
  exact pairFibreSchurBound_energyNormalized_of_tree A c adjusted D hC
    (fun P hP _ => htree P hP)

end QG.Scalar.Scattering
