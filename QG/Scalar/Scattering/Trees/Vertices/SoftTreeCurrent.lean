import QG.Scalar.Scattering.Trees.Vertices.FastPairDivision
import QG.Scalar.Scattering.Trees.Vertices.FastPairGauge
import QG.Scalar.Scattering.Trees.Vertices.SoftTopVariation

/-! The contact and pole terms in the full five-point action, and the
four-point action as the contraction of a conserved current. -/

noncomputable section
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Finset

open private wardPartial_one_pair from QG.Scalar.Scattering.Trees.Vertices.FastPairDivision
open private pairGauge_contraction from QG.Scalar.Scattering.Trees.Vertices.FastPairGauge
open private jetSeed_eq_zero_of_card_ne_one from QG.Scalar.Scattering.Trees.Vertices.FivePropagatorPolynomial

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Bilinear metric and scalar contraction in the variation of the action. -/
def softContract (J V : Mode) : ℂ :=
  (∑ i, ∑ j, J.1 i j * V.1 i j) + J.2 * V.2

theorem softContract_smul (J V : Mode) (z : ℂ) :
    softContract J (z • V) = z * softContract J V := by
  simp only [softContract, Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, smul_eq_mul,
    mul_add, Finset.mul_sum, mul_left_comm z]

theorem softContract_add (J V W : Mode) :
    softContract J (V + W) = softContract J V + softContract J W := by
  simp only [softContract, Prod.fst_add, Prod.snd_add, Matrix.add_apply, mul_add,
    Finset.sum_add_distrib]
  abel

private theorem softSlot_sum (b : ι) (f : Finset ι → ℂ)
    (h : ∀ B : Finset ι, 2 < B.card → f B = 0) :
    ∑ B ∈ univ.powerset.filter (fun B => b ∈ B), f B =
      f {b} + ∑ a ∈ univ.erase b, f {a,b} := by
  let g := fun a : ι => ({a,b} : Finset ι)
  let A := (univ.erase b).image g
  have hne : {b} ∉ A := by
    intro he
    obtain ⟨a,ha,e⟩ := mem_image.mp he
    exact (mem_erase.mp ha).1 (mem_singleton.mp (e ▸ (show a ∈ g a by simp [g])))
  have hi : Set.InjOn g ↑(univ.erase b) := by
    intro a ha d _ he
    have h' : a ∈ g d := he ▸ (show a ∈ g a by simp [g])
    exact (mem_insert.mp h').resolve_right fun h => (mem_erase.mp ha).1 (mem_singleton.mp h)
  rw [← sum_image hi, ← sum_insert hne]
  symm
  apply sum_subset
  · intro B hB
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩
    rcases mem_insert.mp hB with rfl | hb
    · exact mem_singleton_self b
    obtain ⟨a,_,rfl⟩ := mem_image.mp hb
    simp [g]
  intro B hB hn
  have hb := (mem_filter.mp hB).2
  apply h B
  by_contra! hle
  have he := card_erase_of_mem hb
  have hsmall : B.erase b = ∅ ∨ (B.erase b).card = 1 := by
    rw [← card_eq_zero]
    omega
  apply hn
  rcases hsmall with hempty | hone
  · exact mem_insert.mpr (.inl ((insert_erase hb).symm.trans (by rw [hempty]; rfl)))
  obtain ⟨a,ha⟩ := card_eq_one.mp hone
  have hab : a ≠ b := fun h => notMem_erase b B (by simp [ha, h])
  refine mem_insert.mpr (.inr (mem_image.mpr ⟨a,mem_erase.mpr ⟨hab,mem_univ _⟩,?_⟩))
  rw [← insert_erase hb,ha]
  exact Finset.insert_comm a b ∅

/-- Splitting along a label gives one complementary current and a
single sum over its possible partners. -/
private theorem softDensity_current (c : Constants) (k : ι → Four) (u : ι → Mode) (b : ι)
    (hzero : ∑ a, k a = 0) (hs : ∀ a i j, (u a).1 i j = (u a).1 j i) :
    let J := wardEuler c k (wardPartial c k u 1)
    treeDensityAtTop c k (wardPartial c k u 1) =
      softContract (J (univ \ {b})) (u b) +
      ∑ a ∈ univ.erase b, ((squareMass k {a,b})⁻¹ : ℝ) *
        softContract (J (univ \ {a,b})) (pairSeedNumerator c k u {a,b}) := by
  intro J
  let U := wardPartial c k u 1
  let f := fun B => softContract (J (univ \ B)) (U B)
  have hz (B : Finset ι) (hB : 2 < B.card) : f B = 0 := by
    have he : U B = 0 := by
      simp only [U, jetPartialTree, ite_eq_right (ne_of_gt hB), add_zero,
        jetSeed_eq_zero_of_card_ne_one u B (by omega)]
    simp [f, he, softContract]
  rw [softTopVariation c k b hzero U (wardPartial_momentum_zero c k u 1)
    (wardPartial_symm c k u hs 1)]
  change (∑ B ∈ univ.powerset.filter (fun B => b ∈ B), f B) = _
  rw [softSlot_sum b f hz]
  unfold f U
  rw [wardPartial_atSingleton]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  rw [wardPartial_one_pair c k u _ (card_pair (mem_erase.mp ha).1), softContract_smul]

/-- The entire canonical amplitude, including contact interactions.
Only the propagator on the displayed pair contains the marked label. -/
theorem softFive_current (c : Constants) (k : ι → Four) (u : ι → Mode) (b : ι)
    (hcard : Fintype.card ι = 5) (hzero : ∑ a, k a = 0)
    (hs : ∀ a i j, (u a).1 i j = (u a).1 j i)
    (hfree : ∀ a, wardEuler c k (jetSeed u) {a} = 0)
    (hpair : ∀ A : Finset ι, A.card = 2 → squareMass k A ≠ 0) :
    let J := wardEuler c k (wardPartial c k u 1)
    tree c k u =
      softContract (J (univ \ {b})) (u b) +
      ∑ a ∈ univ.erase b, ((squareMass k {a,b})⁻¹ : ℝ) *
        softContract (J (univ \ {a,b})) (pairSeedNumerator c k u {a,b}) :=
  (five_tree_eq_pair_density c k u hcard hzero hs hfree hpair).trans
    (softDensity_current c k u b hzero hs)

/-- On four hard legs the same formula leaves just the chosen singleton.
The three-leg current annihilates every flat gauge on the missing slot. -/
theorem softFour_current (c : Constants) (k : ι → Four) (u : ι → Mode) (b : ι)
    (hcard : Fintype.card ι = 4) (hzero : ∑ a, k a = 0)
    (hs : ∀ a i j, (u a).1 i j = (u a).1 j i)
    (hfree : ∀ a, wardEuler c k (jetSeed u) {a} = 0)
    (hpair : ∀ A : Finset ι, A.card = 2 → squareMass k A ≠ 0) :
    let J := wardEuler c k (wardPartial c k u 1) (univ \ {b})
    softContract J (u b) = tree c k u ∧
    ∀ y, softContract J (flatGauge (derivativeMultiplier k {b}) y, 0) = 0 := by
  intro J
  let U := wardPartial c k u 1
  have hz (B : Finset ι) (hB : B.card ≤ 2) : wardEuler c k U B = 0 :=
    wardPartial_stationary c k u hs hfree 1 (by omega)
      (fun A hA hA' => hpair A (by omega)) B hB
  constructor
  · rw [tree_eq_jetTree, jetTree, hcard]
    change _ = treeDensityAtTop c k U
    rw [softDensity_current c k u b hzero hs]
    symm
    apply add_eq_left.mpr
    refine sum_eq_zero fun a ha => ?_
    have hc : (univ \ {a,b}).card ≤ 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, hcard, card_pair (mem_erase.mp ha).1]
    rw [hz _ hc]
    simp [softContract]
  intro y
  let B := univ \ {b}
  have hU := wardPartial_momentum_zero c k u 1
  have hUs := wardPartial_symm c k u hs 1
  have hc : B.card = 3 := by
    rw [show B = univ \ {b} from rfl, card_sdiff_of_subset (subset_univ _), card_univ, hcard,
      card_singleton]
  have he := jetEulerAt_conserved_of_proper_stationary c k U hU hUs B b
    (by simp [B]) (fun A hA => hz A (by have := card_lt_card hA; omega))
  have hp (i : Index) : derivativeMultiplier k {b} i = -derivativeMultiplier k B i := by
    have ht : ∑ a ∈ ({b} : Finset ι), k a = -∑ a ∈ B, k a :=
      eq_neg_of_add_eq_zero_left ((add_comm _ _).trans
        ((sum_sdiff (subset_univ {b})).trans hzero))
    simp only [derivativeMultiplier, ht, minkowski, Prod.fst_neg, Prod.snd_neg, inner_neg_left]
    push_cast
    ring
  rw [softContract, mul_zero, add_zero]
  apply pairGauge_contraction _ _ _ (WardJet.jetEulerAt_metric_symm c k U hU hUs B)
  intro j
  simp only [hp, neg_mul, Finset.sum_neg_distrib, he, neg_zero]

end QG.Scalar.Scattering
