import QG.ScalarModel.FitLaw

/-! Geometric corrections and Theorem 2. Prices count absolute coefficients, including
repetitions, without evaluating a density. -/

noncomputable section
open Finset
namespace QG.Approximation
open ScalarModel

abbrev ArityBlocks := ∀ j : ℕ, List (ℝ × Contraction j)

def blockPrice {j : ℕ} (l : List (ℝ × Contraction j)) : ℝ :=
  (l.map fun a => |a.1|).sum

theorem blockPrice_nonneg {j : ℕ} (l : List (ℝ × Contraction j)) :
    0 ≤ blockPrice l := by
  apply List.sum_nonneg
  intro r hr
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hr
  exact abs_nonneg _

/-- One majorant before either count, degree, strength or shape is chosen. -/
def seriesOfBounds (b : ArityBlocks) (protect : ∀ j, j < 5 → b j = [])
    (price : ℕ → ℝ) (bound : ∀ j, blockPrice (b j) ≤ price j)
    (summable : Summable price) (budget : ∑' j, price j < 1)
    (threshold : ℕ → ℕ → ℕ) (jet : ∀ g s, 4 ≤ threshold g s)
    (wall : ℕ → ℝ)
    (confine : ∀ d, 0 < wall d ∧ wall d ≤ Real.exp (-((d : ℝ) + 2) ^ 2)) :
    Series :=
  have h : Summable fun j => blockPrice (b j) :=
    .of_nonneg_of_le (fun j => blockPrice_nonneg (b j)) bound summable
  { coeff := b
    protect := protect
    summable := h
    budget := (h.tsum_le_tsum bound summable).trans_lt budget
    threshold := threshold
    jet := jet
    wall := wall
    confine := confine }

theorem finitePrice_lt_one (b : Series) (t : Finset ℕ) :
    ∑ j ∈ t, blockPrice (b.coeff j) < 1 :=
  (b.summable.sum_le_tsum t (fun _ _ => blockPrice_nonneg _)).trans_lt b.budget

/-- The same cutoff works even for different choices of the blocks
and arbitrary finite subsets above the cutoff, given a shared bound. -/
theorem uniformPriceTail {p : ℕ → ℝ} (hp : Summable p) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ b : ArityBlocks, (∀ j, blockPrice (b j) ≤ p j) →
      ∀ t : Finset ℕ, (∀ j ∈ t, N < j) → ∑ j ∈ t, blockPrice (b j) < ε := by
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hp ε hε
  refine ⟨s.sup id, fun b hb t ht => ?_⟩
  have hdisj : Disjoint t s := disjoint_left.mpr fun j hj hjs =>
    (ht j hj).not_ge (le_sup (f := id) hjs)
  exact (sum_le_sum fun j _ => hb j).trans_lt
    ((le_abs_self _).trans_lt (by simpa only [Real.norm_eq_abs] using hs t hdisj))

/-- Inclusive arity cutoffs, as in the finite symbol. -/
theorem seriesTail (b : Series) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ d ≥ N, ∀ D ≥ d,
      |(∑ j ∈ range (D+1), blockPrice (b.coeff j)) -
        ∑ j ∈ range (d+1), blockPrice (b.coeff j)| < ε := by
  obtain ⟨N, hN⟩ := uniformPriceTail b.summable ε hε
  refine ⟨N, fun d hd D hD => ?_⟩
  rw [← sum_Ico_eq_sub _ (Nat.succ_le_succ hD),
    abs_of_nonneg (sum_nonneg fun _ _ => blockPrice_nonneg _)]
  exact hN b.coeff (fun _ => le_rfl) _ fun _ hj =>
    hd.trans_lt (Nat.lt_of_succ_le (mem_Ico.mp hj).1)

/-- Agreement of a frozen prefix concerns the entire earlier germ,
including higher terms at each earlier arity. -/
def AgreesThrough (J : ℕ) (b b' : ArityBlocks) : Prop := ∀ j ≤ J, b j = b' j

variable {J d : ℕ} {b b' : Series} {c : Constants}

theorem frozenGerm (h : AgreesThrough J b.coeff b'.coeff) (hd : d ≤ J)
    (C : Chart c) : b.germ C d = b'.germ C d := by
  funext z
  unfold Series.germ
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [h j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hd)]

theorem frozenJet (h : AgreesThrough J b.coeff b'.coeff) (hd : d ≤ J)
    {g s : ℕ} (C : Chart c) (B : Resolution g s) (p : SymbolPoly (g+s)) :
    Jet C b B d p ↔ Jet C b' B d p := by
  unfold Jet
  rw [frozenGerm h hd C]

end QG.Approximation
