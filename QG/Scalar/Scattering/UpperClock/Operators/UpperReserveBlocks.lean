import QG.Scalar.Scattering.UpperClock.Operators.CanonicalMesh
import QG.Canonical.CellReserve

/-! Choice of the reserve start and placement of the exact coarse blocks on
the canonical fine mesh. -/

noncomputable section
open Set Filter
open scoped Topology Classical

namespace QG.Canonical.CellReserve
open ScalarModel RadialDelay

private theorem edge_ge_threshold (M : UpperMesh) (j : ℕ) : M.B ≤ M.edge j :=
  M.first ▸ M.ordered.monotone (Nat.zero_le j)

private theorem no_edge_inside (M : UpperMesh) {j : ℕ} {e : ℝ} (he : e ∈ range M.edge) :
    e ∉ Ioo (M.edge j) (M.edge (j+1)) := by
  obtain ⟨k, rfl⟩ := he
  rintro ⟨h₁, h₂⟩
  have hj : j < k := M.ordered.lt_iff_lt.mp h₁
  exact h₂.not_ge (M.ordered.monotone (Nat.succ_le_of_lt hj))

private theorem coarseEdge_strictMono (n : ℕ) :
    StrictMono (coarseEdge n) := by
  intro i j h
  unfold coarseEdge
  exact zpow_lt_zpow_right₀ (by norm_num) (by exact_mod_cast Nat.add_lt_add_left h n)

private theorem coarseEdge_tendsto (n : ℕ) : Tendsto (coarseEdge n) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have ht : Tendsto (fun j : ℕ => (8 : ℝ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ht.eventually (eventually_ge_atTop b)] with j hj
  exact hj.trans (by
    rw [coarseEdge, ← Nat.cast_add, zpow_natCast]
    exact pow_le_pow_right₀ (by norm_num) (by omega))

private theorem exists_first_coarse (E : ℝ) :
    ∃ k : ℕ, 4 * E ≤ (8 : ℝ)^k :=
  ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 8)).eventually
    (eventually_ge_atTop (4 * E))).exists

/-- With the original reserve floor at least one, the mesh constructed from
that floor has the exact dyadic and coarse boundaries needed by the
physical reserve. Every fine cell lies in a single coarse block. -/
theorem exists_upperReserveBlocks (B a ε : ℝ) (r : ℕ) (hB : 0 < B)
    (ha : a ∈ Ioc 0 4) (he : 0 < ε) (hR : B < reserveStart a r)
    (h₁ : 1 ≤ reserveStart a r) :
    ∃ (M : UpperMesh) (C : Blocks M),
      M.B = B ∧ M.ε = ε ∧ C.a = a ∧ C.trialPower = r := by
  let E := reserveStart a r
  let f := Nat.find (exists_first_coarse E)
  have hf : 4 * E ≤ (8 : ℝ)^f := Nat.find_spec (exists_first_coarse E)
  obtain ⟨M, hMB, hMε, hE, hdyad, hcoarse⟩ :=
    QG.Scalar.Scattering.exists_canonicalUpperMesh B E ε hB hR he
  have hco (i : ℕ) : coarseEdge f i ∈ range M.edge := by
    rw [coarseEdge, ← Nat.cast_add, zpow_natCast]
    exact hcoarse (f+i) (hf.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)))
  have hbound (j : ℕ) : ∃ i, M.edge j < coarseEdge f i :=
    ((coarseEdge_tendsto f).eventually (eventually_gt_atTop (M.edge j))).exists
  let b (j : ℕ) := Nat.find (hbound j)
  refine ⟨M, {
    a := a
    a_pos := ha.1
    trialPower := r
    firstPower := f
    firstUpper := ?_
    firstLeast := ?_
    reserveBoundary := hE
    layerBoundaries := ?_
    coarseBoundaries := hco
    block := b
    cellInBlock := ?_ }, hMB, hMε, rfl, rfl⟩
  · simpa only [coarseEdge, Nat.cast_zero, add_zero, zpow_natCast] using hf
  · intro k hk
    by_cases hk₀ : 0 ≤ k
    · let n := k.toNat
      have hn : (n : ℤ) = k := Int.toNat_of_nonneg hk₀
      have hnf : n < f := by exact_mod_cast (show (n : ℤ) < (f : ℤ) from hn ▸ hk)
      have h := Nat.find_min (exists_first_coarse E) hnf
      rw [← hn, zpow_natCast]
      exact lt_of_not_ge h
    · have hk' : k < 0 := lt_of_not_ge hk₀
      have h := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 8) hk'
      rw [zpow_zero] at h
      exact h.trans_le (by linarith)
  · intro j hj
    apply hdyad j
    calc
      E = (a / 4) * (2 : ℝ)^r := by unfold E reserveStart; ring
      _ ≤ 1 * (2 : ℝ)^r := mul_le_mul_of_nonneg_right (by linarith [ha.2]) (by positivity)
      _ ≤ (2 : ℝ)^j := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj
  · intro j z hz
    have hlt : M.edge j < coarseEdge f (b j) := Nat.find_spec (hbound j)
    have hright : M.edge (j+1) ≤ coarseEdge f (b j) :=
      le_of_not_gt fun hh => no_edge_inside M (hco (b j)) ⟨hlt, hh⟩
    refine ⟨?_, hz.2.trans_le hright⟩
    apply le_trans _ hz.1
    cases hj : b j with
    | zero => exact edge_ge_threshold M j
    | succ k =>
      change coarseEdge f k ≤ M.edge j
      apply le_of_not_gt
      apply Nat.find_min (hbound j)
      change k < b j
      rw [hj]
      exact Nat.lt_succ_self k

/-- The dyadic trial start can pass an arbitrary prescribed high floor while
retaining the original exact placement of all mesh boundaries. -/
theorem exists_highUpperReserveBlocks (B a ε R : ℝ) (hB : 0 < B)
    (ha : a ∈ Ioc 0 4) (he : 0 < ε) :
    ∃ (M : UpperMesh) (C : Blocks M), M.B = B ∧ M.ε = ε ∧ C.a = a ∧
      1 ≤ C.Eres ∧ R < C.Eres := by
  have ht : Tendsto (fun r : ℕ => (2 : ℝ)^r) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hn : 0 < a / 4 := by linarith [ha.1]
  obtain ⟨r, hr⟩ := (ht.eventually
    (eventually_gt_atTop (max (max B R) 1 / (a / 4)))).exists
  have hE : max (max B R) 1 < reserveStart a r := by
    rw [show reserveStart a r = (2 : ℝ)^r * (a/4) by unfold reserveStart; ring]
    exact (div_lt_iff₀ hn).mp hr
  have hb' := ((le_max_left B R).trans (le_max_left (max B R) 1)).trans_lt hE
  have hR' := ((le_max_right B R).trans (le_max_left (max B R) 1)).trans_lt hE
  have h₁' := (le_max_right (max B R) 1).trans_lt hE
  obtain ⟨M, C, hm, hε, hc, ht⟩ := exists_upperReserveBlocks B a ε r hB ha he hb' h₁'.le
  refine ⟨M, C, hm, hε, hc, ?_⟩
  simpa only [Blocks.Eres, hc, ht] using And.intro h₁'.le hR'

end QG.Canonical.CellReserve
