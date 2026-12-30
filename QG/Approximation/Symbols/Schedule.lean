import QG.Approximation.Symbols.Budget
import QG.Approximation.Symbols.Rectangles

/-! Volume I · Freeze every completed arity block, not just the endpoints. Take a single
wall for all active rectangles at a given even degree. -/

noncomputable section
open Finset Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel

structure Degrees where
  J : ℕ → ℕ
  first : 4 ≤ J 0
  even : ∀ i, Even (J i)
  increasing : StrictMono J

namespace Degrees
variable (q : Degrees)

def threshold (g s : ℕ) := q.J (countIndex g s)

theorem jet (g s : ℕ) : 4 ≤ q.threshold g s :=
  q.first.trans (q.increasing.monotone (Nat.zero_le _))

theorem unbounded (j : ℕ) : ∃ i, j ≤ q.J i := ⟨j, q.increasing.id_le j⟩

def owner (j : ℕ) := Nat.find (q.unbounded j)

theorem owner_le (j i : ℕ) : q.owner j ≤ i ↔ j ≤ q.J i :=
  ⟨fun h => (Nat.find_spec (q.unbounded j)).trans (q.increasing.monotone h),
    Nat.find_min' (q.unbounded j)⟩

theorem owner_succ {d i : ℕ} (h : q.J i < d) (h' : d ≤ q.J (i+1)) :
    q.owner d = i+1 := by
  have hs := (q.owner_le d _).mpr h'
  have hl := mt (q.owner_le d i).mp h.not_ge
  omega

/-- The most recent *completed* stage. Only used for d ≥ J₀. -/
def stage (d : ℕ) := q.owner (d+1) - 1

theorem stage_interval {d : ℕ} (hd : q.J 0 ≤ d) :
    q.J (q.stage d) ≤ d ∧ d < q.J (q.stage d + 1) := by
  have h : 0 < q.owner (d+1) := Nat.pos_of_ne_zero fun e =>
    (Nat.not_succ_le_self _) (((q.owner_le _ 0).mp e.le).trans hd)
  have hl : q.stage d < q.owner (d+1) := Nat.sub_lt h one_pos
  exact ⟨Nat.le_of_not_gt (fun he => hl.not_ge ((q.owner_le _ _).mpr he)),
    (q.owner_le (d+1) _).mp (Nat.sub_add_cancel h).symm.le⟩

theorem stage_ge {d i : ℕ} (hd : q.J i ≤ d) : i ≤ q.stage d := by
  have h := (q.stage_interval ((q.increasing.monotone (Nat.zero_le i)).trans hd)).2
  exact Nat.le_of_lt_succ (q.increasing.lt_iff_lt.mp (hd.trans_lt h))

def block (i : ℕ) : Finset ℕ := Ico (q.J i + 1) (q.J (i+1) + 1)

theorem mem_block {d i : ℕ} : d ∈ q.block i ↔ q.J i < d ∧ d ≤ q.J (i+1) := by
  simp [block]

theorem sum_through (p : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (q.J n+1), p j =
      (∑ j ∈ range (q.J 0+1), p j) + ∑ i ∈ range n, ∑ j ∈ q.block i, p j := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_rhs => rhs; rw [sum_range_succ]
    rw [← add_assoc, ← ih]
    exact (sum_range_add_sum_Ico p (Nat.succ_le_succ (q.increasing (Nat.lt_succ_self n)).le)).symm

/-- Allows an uncontrolled finite prefix on an arbitrary fixed shape box. -/
theorem summable_blocks {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j)
    (h : Summable (fun i => ∑ j ∈ q.block i, p j)) :
    Summable p ∧ ∑' j, p j ≤ (∑ j ∈ range (q.J 0+1), p j) +
      ∑' i, ∑ j ∈ q.block i, p j := by
  have bound (n : ℕ) : ∑ j ∈ range n, p j ≤ (∑ j ∈ range (q.J 0+1), p j) +
      ∑' i, ∑ j ∈ q.block i, p j := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono
      (show n ≤ q.J n+1 from (q.increasing.id_le n).trans (Nat.le_succ _)))
      (fun j _ _ => hp j))
    rw [sum_through]
    exact add_le_add_right (h.sum_le_tsum _ (fun _ _ => sum_nonneg fun _ _ => hp _)) _
  exact ⟨summable_of_sum_range_le hp bound, Real.tsum_le_of_sum_range_le hp bound⟩

end Degrees

def allowance (i : ℕ) : ℝ := 1/4 * (1/2 : ℝ) ^ i

theorem allowance_sum : HasSum allowance (1/2) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num)).mul_left (1/4)
  norm_num at h
  exact h

/-- Cumulative data. Later choices may alter every unused entry. -/
structure ArityInduction (q : Degrees) where
  blocks : ℕ → ArityBlocks
  start : ∀ j ≤ q.J 0, blocks 0 j = []
  freeze : ∀ i, AgreesThrough (q.J i) (blocks (i+1)) (blocks i)
  price : ∀ i, ∑ j ∈ q.block i, blockPrice (blocks (i+1) j) ≤ allowance i

namespace ArityInduction
variable {q : Degrees} (P : ArityInduction q)

def limit : ArityBlocks := fun j => P.blocks (q.owner j) j

theorem agree (i : ℕ) : AgreesThrough (q.J i) P.limit (P.blocks i) := by
  intro j hj
  have ho := (q.owner_le _ _).mpr hj
  clear hj
  induction i, ho using Nat.le_induction with
  | base => rfl
  | succ i hi ih => exact ih.trans (P.freeze i j ((q.owner_le _ _).mp hi)).symm

theorem protect (j : ℕ) (hj : j < 5) : P.limit j = [] :=
  let he := (show j ≤ 4 by omega).trans q.first
  (P.agree 0 j he).trans (P.start j he)

theorem price_bound : Summable (fun j => blockPrice (P.limit j)) ∧
    ∑' j, blockPrice (P.limit j) ≤ 1/2 := by
  let p := fun j => blockPrice (P.limit j)
  have hp (j : ℕ) : 0 ≤ p j := blockPrice_nonneg _
  have hb (i : ℕ) : ∑ j ∈ q.block i, p j ≤ allowance i := by
    refine le_trans (le_of_eq (sum_congr rfl fun j hj => ?_)) (P.price i)
    exact congrArg blockPrice (P.agree _ j (q.mem_block.mp hj).2)
  have hs := Summable.of_nonneg_of_le (fun i => sum_nonneg fun j _ => hp j)
    hb allowance_sum.summable
  obtain ⟨h1, h2⟩ := q.summable_blocks hp hs
  have h0 : ∑ j ∈ range (q.J 0+1), p j = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    simp [p, P.agree 0 j hj', P.start j hj', blockPrice]
  rw [h0, zero_add] at h2
  exact ⟨h1, h2.trans ((hs.tsum_le_tsum hb allowance_sum.summable).trans_eq allowance_sum.tsum_eq)⟩

def series (η : ℕ → ℝ)
    (wall : ∀ d, 0 < η d ∧ η d ≤ Real.exp (-((d : ℝ) + 2)^2)) : Series :=
  seriesOfBounds P.limit P.protect (fun j => blockPrice (P.limit j)) (fun _ => le_rfl)
    P.price_bound.1 (P.price_bound.2.trans_lt (by norm_num)) q.threshold q.jet η wall

end ArityInduction

/-- Every test may include all shapes in the enlarged box, compact test
sets and all suffixes at its rectangle. Only the indices are finite here. -/
theorem chooseWalls (q : Degrees) (P : Counts → ℕ → ℝ → Prop)
    (small : ∀ a d, Even d → q.J a.index ≤ d → ∀ᶠ r in 𝓝[>] (0 : ℝ), P a d r) :
    ∃ η : ℕ → ℝ, (∀ d, 0 < η d ∧ η d ≤ Real.exp (-((d : ℝ) + 2)^2)) ∧
      ∀ a d, Even d → q.J a.index ≤ d → ∀ w : Wall, P a d (w.val * η d) := by
  have atDegree (d : ℕ) :
      ∃ e : ℝ, (0 < e ∧ e ≤ Real.exp (-((d : ℝ) + 2)^2)) ∧
        ∀ a, Even d → q.J a.index ≤ d → ∀ w : Wall, P a d (w.val * e) := by
    have all : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i ∈ range d,
        Even d → q.J (Counts.visit i).index ≤ d → P (Counts.visit i) d r := by
      rw [eventually_all_finset]
      intro i _
      by_cases h : Even d ∧ q.J (Counts.visit i).index ≤ d
      · exact (small _ _ h.1 h.2).mono fun _ hr _ _ => hr
      · exact Eventually.of_forall fun _ hd hi => False.elim (h ⟨hd,hi⟩)
    obtain ⟨δ, hδ, hP⟩ := (nhdsGT_basis 0).eventually_iff.mp all
    let e := min (δ/3) (Real.exp (-((d:ℝ)+2)^2))
    have he : 0 < e := by unfold e; positivity
    refine ⟨e, ⟨he, min_le_right _ _⟩, fun a hd ha w => ?_⟩
    have hw : w.val * e ∈ Set.Ioo (0:ℝ) δ := by
      have he' : e ≤ δ / 3 := min_le_left _ _
      exact ⟨mul_pos (lt_of_lt_of_le zero_lt_one w.property.1) he,
        by nlinarith [w.property.2]⟩
    have hi : a.index - 1 ∈ range d :=
      mem_range.mpr ((Nat.sub_lt a.pos one_pos).trans_le ((q.increasing.id_le _).trans ha))
    have h := hP hw _ hi hd
    rw [Counts.visit_index] at h
    exact h ha
  choose η hη hP using atDegree
  exact ⟨η, hη, fun a d => hP d a⟩

end QG.Approximation
