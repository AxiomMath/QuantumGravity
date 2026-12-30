import QG.Scalar.Scattering.Trees.Vertices.FiveStationaryReduction
import QG.Scalar.Scattering.Trees.Vertices.JetPropagatorSupport

/-! A single finite polynomial describes the five-leg rest-tree numerator.
Independent pair variables in each monomial correspond to disjoint pairs. -/

noncomputable section
open scoped BigOperators Matrix Matrix.Norms.Frobenius
namespace QG.Scalar.Scattering
open ScalarModel MvPolynomial PropagatorSupport

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev PairSlot (ι : Type) := {B : Finset ι // B.card = 2}

inductive PairDensityVariable (ι : Type)
  | propagator (B : PairSlot ι)
  | metric (B : Finset ι) (i j : Index)
  | scalar (B : Finset ι)
  | derivative (B : Finset ι) (i : Index)
  deriving DecidableEq

/-- Counting occurrences of a label counts only propagators whose pair
contains that label. -/
def pairVariableWeight (l : ι) : PairDensityVariable ι → ℕ
  | .propagator B => if l ∈ B.val then 1 else 0
  | _ => 0

private abbrev P (ι : Type) := MvPolynomial (PairDensityVariable ι) ℂ

private def pairDensityInput (B : Finset ι) : JetMode (P ι) :=
  let mode : JetMode (P ι) := (Matrix.of (fun i j => X (.metric B i j)), X (.scalar B))
  if h : B.card = 2 then (X (PairDensityVariable.propagator ⟨B, h⟩) : P ι) • mode
  else if B.card = 1 then mode
  else 0

/-- A polynomial with independent variables for pair propagators,
propagator numerators, singleton fields and Fourier multipliers. -/
def pairDensityPolynomial (c : Constants) : P ι :=
  jetLagrangianAt (C c.vertex) (C (2 / (c.vertex : ℂ)^2)) (C ((2 : ℂ)⁻¹)) (C 1)
    (fun B i => X (.derivative B i)) pairDensityInput Finset.univ

omit [Fintype ι] in
private theorem pairDensity_metric_weight (l : ι) (B : Finset ι) (i j : Index) :
    WeightBound (pairVariableWeight l) (slot l B) ((pairDensityInput B).1 i j) := by
  unfold pairDensityInput
  split
  · next h =>
    simp only [Prod.smul_fst, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hp := WeightBound.var (w := pairVariableWeight l) (.propagator ⟨B, h⟩)
    have hm : WeightBound (pairVariableWeight l) 0 (X (.metric B i j)) :=
      WeightBound.var (w := pairVariableWeight l) (.metric B i j)
    exact hp.mul_zeroWeight_right hm
  · split
    · have hm : WeightBound (pairVariableWeight l) 0 (X (.metric B i j)) :=
        WeightBound.var (w := pairVariableWeight l) (.metric B i j)
      exact hm.mono (Nat.zero_le (slot l B))
    · simpa only [Prod.fst_zero, Matrix.zero_apply] using
        (WeightBound.zero (w := pairVariableWeight l) (n := slot l B))

omit [Fintype ι] in
private theorem pairDensity_scalar_weight (l : ι) (B : Finset ι) :
    WeightBound (pairVariableWeight l) (slot l B) (pairDensityInput B).2 := by
  unfold pairDensityInput
  split
  · next h =>
    simp only [Prod.smul_snd, smul_eq_mul]
    have hp := WeightBound.var (w := pairVariableWeight l) (.propagator ⟨B, h⟩)
    have hm : WeightBound (pairVariableWeight l) 0 (X (.scalar B)) :=
      WeightBound.var (w := pairVariableWeight l) (.scalar B)
    exact hp.mul_zeroWeight_right hm
  · split
    · have hm : WeightBound (pairVariableWeight l) 0 (X (.scalar B)) :=
        WeightBound.var (w := pairVariableWeight l) (.scalar B)
      exact hm.mono (Nat.zero_le (slot l B))
    · simpa only [Prod.snd_zero] using
        (WeightBound.zero (w := pairVariableWeight l) (n := slot l B))

theorem pairDensityPolynomial_weight (c : Constants) (l : ι) :
    WeightBound (pairVariableWeight l) 1 (pairDensityPolynomial (ι := ι) c) := by
  let d : Finset ι → Index → P ι := fun B i => X (.derivative B i)
  have hd (B : Finset ι) (i : Index) : WeightBound (pairVariableWeight l) 0 (d B i) :=
    WeightBound.var (w := pairVariableWeight l) (.derivative B i)
  have h := density_bound (pairVariableWeight l) l (C c.vertex) (C (2 / (c.vertex : ℂ)^2))
    (C ((2 : ℂ)⁻¹)) (C 1) (WeightBound.const _) (WeightBound.const _)
    (WeightBound.const _) (WeightBound.const _) d hd pairDensityInput
      (pairDensity_metric_weight l) (pairDensity_scalar_weight l) Finset.univ
  change WeightBound (pairVariableWeight l) (slot l Finset.univ) (pairDensityPolynomial c) at h
  simpa only [slot, Finset.mem_univ, ite_true] using h

def pairSeedNumerator (c : Constants) (k : ι → Four) (u : ι → Mode) (B : Finset ι) : Mode :=
  if B.card = 2 then jetDeDonder (2 : ℂ)⁻¹ 1 (wardEuler c k (jetSeed u) B) else jetSeed u B

/-- Reinsert the canonical inputs into the polynomial. -/
def pairDensityAssignment (c : Constants) (k : ι → Four) (u : ι → Mode) :
    PairDensityVariable ι → ℂ
  | .propagator B => ((squareMass k B.val)⁻¹ : ℝ)
  | .metric B i j => (pairSeedNumerator c k u B).1 i j
  | .scalar B => (pairSeedNumerator c k u B).2
  | .derivative B i => derivativeMultiplier k B i

private theorem jetSeed_eq_zero_of_card_ne_one (u : ι → Mode) (B : Finset ι)
    (hB : B.card ≠ 1) : jetSeed u B = 0 := by
  unfold jetSeed
  apply Finset.sum_eq_zero
  intro a _
  have he : B ≠ {a} := fun he => hB (by rw [he, Finset.card_singleton])
  exact ite_eq_right he

private theorem jetDeDonder_by_weight (t : ℂ) (J : Mode) :
    jetDeDonder (2 : ℂ)⁻¹ t J = t • jetDeDonder (2 : ℂ)⁻¹ 1 J := by
  simp only [jetDeDonder, one_smul]

private theorem eval_pairDensityInput (c : Constants) (k : ι → Four) (u : ι → Mode) (B : Finset ι) :
    jetModeMap (MvPolynomial.eval (pairDensityAssignment c k u)) (pairDensityInput B) =
      wardPartial c k u 1 B := by
  let f := MvPolynomial.eval (pairDensityAssignment c k u)
  have hm : jetModeMap f (Matrix.of (fun i j => X (.metric B i j)), X (.scalar B)) =
      pairSeedNumerator c k u B := by
    apply Prod.ext
    · ext i j
      change f (X (.metric B i j)) = _
      exact eval_X _
    · change f (X (.scalar B)) = _
      exact eval_X _
  by_cases hB : B.card = 2
  · have h₁ : B.card ≠ 1 := by omega
    simp only [pairDensityInput, dite_eq_left hB, map_jetMode_smul, hm, f, eval_X,
      pairDensityAssignment, pairSeedNumerator, ite_eq_left hB, wardPartial, jetPartialTree,
      jetSeed_eq_zero_of_card_ne_one u B h₁, zero_add, wardEuler]
    exact (jetDeDonder_by_weight _ _).symm
  · simp only [pairDensityInput, dite_eq_right hB, wardPartial, jetPartialTree, ite_eq_right hB, add_zero]
    by_cases h₁ : B.card = 1
    · simpa only [ite_eq_left h₁, pairSeedNumerator, ite_eq_right hB] using hm
    · simp only [ite_eq_right h₁, jetSeed_eq_zero_of_card_ne_one u B h₁, map_zero]

/-- On the conserving five-leg shell this is an exact polynomial evaluation
of the tree using only the inverse pair masses. -/
theorem five_tree_eq_eval_pairDensity (c : Constants) (k : ι → Four) (u : ι → Mode)
    (hcard : Fintype.card ι = 5) (hzero : ∑ a, k a = 0)
    (hs : ∀ a i j, (u a).1 i j = (u a).1 j i)
    (hfree : ∀ a, wardEuler c k (jetSeed u) {a} = 0)
    (hpair : ∀ A : Finset ι, A.card = 2 → squareMass k A ≠ 0) :
    tree c k u = (pairDensityPolynomial c).eval (pairDensityAssignment c k u) := by
  rw [five_tree_eq_pair_density c k u hcard hzero hs hfree hpair]
  unfold pairDensityPolynomial treeDensityAtTop
  rw [map_jetLagrangianAt]
  simp only [eval_C, eval_X, pairDensityAssignment, eval_pairDensityInput]

/-- A nonzero monomial has at most one propagator through a specified
external label, counting multiplicities. -/
theorem pairDensityPolynomial_support_at_label (c : Constants)
    (m : PairDensityVariable ι →₀ ℕ) (hm : m ∈ (pairDensityPolynomial c).support) (l : ι) :
    ∑ r ∈ m.support.filter (fun r => pairVariableWeight l r = 1), m r ≤ 1 := by
  have h := pairDensityPolynomial_weight c l m hm
  rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_filter] at *
  convert h using 1
  apply Finset.sum_congr rfl
  intro r _
  cases r with
  | propagator B => by_cases hb : l ∈ B.val <;> simp [pairVariableWeight, hb]
  | metric B i j => simp [pairVariableWeight]
  | scalar B => simp [pairVariableWeight]
  | derivative B i => simp [pairVariableWeight]

/-- Every pair denominator occurs to at most the first power. -/
theorem pairDensityPolynomial_propagator_exponent (c : Constants)
    (m : PairDensityVariable ι →₀ ℕ) (hm : m ∈ (pairDensityPolynomial c).support) (B : PairSlot ι) :
    m (.propagator B) ≤ 1 := by
  by_cases h0 : m (.propagator B) = 0
  · simp [h0]
  obtain ⟨l, hl⟩ := Finset.card_pos.mp (by rw [B.property]; decide : 0 < B.val.card)
  have hM : PairDensityVariable.propagator B ∈
      m.support.filter (fun r => pairVariableWeight l r = 1) :=
    Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h0, by simp [pairVariableWeight, hl]⟩
  exact (Finset.single_le_sum (f := fun r => m r) (fun _ _ => Nat.zero_le _) hM).trans
    (pairDensityPolynomial_support_at_label c m hm l)

/-- Simultaneous pair denominators use disjoint external labels. -/
theorem pairDensityPolynomial_propagators_disjoint (c : Constants)
    (m : PairDensityVariable ι →₀ ℕ) (hm : m ∈ (pairDensityPolynomial c).support)
    {B D : PairSlot ι} (hne : B ≠ D)
    (hB : m (.propagator B) ≠ 0) (hD : m (.propagator D) ≠ 0) :
    Disjoint B.val D.val := by
  apply Finset.disjoint_left.mpr
  intro l hlB hlD
  let S := m.support.filter (fun r => pairVariableWeight l r = 1)
  have hBS : PairDensityVariable.propagator B ∈ S :=
    Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hB, by simp [pairVariableWeight, hlB]⟩
  have hDS : PairDensityVariable.propagator D ∈ S :=
    Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hD, by simp [pairVariableWeight, hlD]⟩
  have hset : {PairDensityVariable.propagator B, PairDensityVariable.propagator D} ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨hBS, Finset.singleton_subset_iff.mpr hDS⟩
  have h := (Finset.sum_le_sum_of_subset_of_nonneg hset (fun r _ _ => Nat.zero_le (m r))).trans
    (pairDensityPolynomial_support_at_label c m hm l)
  rw [Finset.sum_pair (fun he => hne (PairDensityVariable.propagator.inj he))] at h
  omega

end QG.Scalar.Scattering
