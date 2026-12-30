import QG.Scalar.Scattering.UpperClock.Operators.Mesh
import QG.Canonical.RadialDelay

/-! An ordered enumeration of the upper cells in the canonical radial mesh. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering
namespace UpperMesh

variable {b : ℕ → ℝ} {ε : ℝ} (M : UpperMesh b ε)

private def startIndex (n : ℕ) : ℕ := ∑ k ∈ Finset.range n, (M.part k).count

private theorem startIndex_succ (n : ℕ) :
    M.startIndex (n+1) = M.startIndex n + (M.part n).count :=
  Finset.sum_range_succ _ _

private theorem startIndex_strictMono : StrictMono M.startIndex :=
  strictMono_nat_of_lt_succ fun n => by
    rw [startIndex_succ]
    have h := (M.part n).positive
    omega

private theorem le_startIndex (n : ℕ) : n ≤ M.startIndex n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [startIndex_succ]
    have h := (M.part n).positive
    omega

private theorem exists_nextStart (j : ℕ) : ∃ n, j < M.startIndex (n+1) :=
  ⟨j, (Nat.lt_succ_self j).trans_le (M.le_startIndex _)⟩

private def blockAt (j : ℕ) : ℕ := Nat.find (M.exists_nextStart j)

private theorem blockAt_bounds (j : ℕ) :
    M.startIndex (M.blockAt j) ≤ j ∧ j < M.startIndex (M.blockAt j + 1) := by
  refine ⟨?_, Nat.find_spec (M.exists_nextStart j)⟩
  cases hn : M.blockAt j with
  | zero => simp [startIndex]
  | succ n =>
    exact le_of_not_gt (Nat.find_min (M.exists_nextStart j)
      (show n < M.blockAt j from hn ▸ Nat.lt_succ_self n))

private theorem blockAt_eq {j n : ℕ} (h₁ : M.startIndex n ≤ j)
    (h₂ : j < M.startIndex (n+1)) : M.blockAt j = n := by
  apply le_antisymm (Nat.find_min' (M.exists_nextStart j) h₂)
  by_contra! h
  exact (M.blockAt_bounds j).2.not_ge
    ((M.startIndex_strictMono.monotone (Nat.succ_le_of_lt h)).trans h₁)

private def cellAt (j : ℕ) : M.Index :=
  ⟨M.blockAt j, ⟨j - M.startIndex (M.blockAt j), by
    obtain ⟨hl, hu⟩ := M.blockAt_bounds j
    rw [M.startIndex_succ] at hu
    omega⟩⟩

private theorem cellAt_first (n : ℕ) :
    M.lower (M.cellAt (M.startIndex n)) = b n := by
  have h := M.blockAt_eq (le_rfl (a := M.startIndex n))
    (M.startIndex_strictMono (Nat.lt_succ_self n))
  change (M.part (M.blockAt (M.startIndex n))).point
    (M.startIndex n - M.startIndex (M.blockAt (M.startIndex n))) = b n
  rw [h, Nat.sub_self, (M.part n).start]

private theorem cellAt_adjacent (j : ℕ) :
    M.lower (M.cellAt (j+1)) = M.upper (M.cellAt j) := by
  let n := M.blockAt j
  obtain ⟨hl, hu⟩ : M.startIndex n ≤ j ∧ j < M.startIndex (n+1) := M.blockAt_bounds j
  by_cases h : j+1 < M.startIndex (n+1)
  · have hb : M.blockAt (j+1) = n := M.blockAt_eq (hl.trans (Nat.le_succ j)) h
    have heq : j + 1 - M.startIndex n = j - M.startIndex n + 1 := by omega
    change (M.part (M.blockAt (j+1))).point (j+1 - M.startIndex (M.blockAt (j+1))) =
      (M.part n).point (j - M.startIndex n + 1)
    rw [hb, heq]
  · have hx : j+1 = M.startIndex (n+1) := by omega
    rw [hx, M.cellAt_first]
    change b (n+1) = (M.part n).point (j - M.startIndex n + 1)
    have heq : j - M.startIndex n + 1 = (M.part n).count := by
      rw [M.startIndex_succ] at hx
      omega
    rw [heq, (M.part n).stop]

/-- Enumerating the subintervals preserves all canonical upper mesh bounds. -/
def canonical (he : 0 < ε) : QG.Canonical.RadialDelay.UpperMesh where
  B := b 0
  low := M.start
  edge j := M.lower (M.cellAt j)
  first := by
    have hz : M.startIndex 0 = 0 := by simp [startIndex]
    exact (congrArg (fun j => M.lower (M.cellAt j)) hz.symm).trans (M.cellAt_first 0)
  ordered := strictMono_nat_of_lt_succ fun j => by
    rw [M.cellAt_adjacent]
    exact (M.endpoints (M.cellAt j)).2.1
  unbounded := by
    have hi : StrictMono (fun j => M.lower (M.cellAt j)) :=
      strictMono_nat_of_lt_succ fun j => by
        rw [M.cellAt_adjacent]
        exact (M.endpoints (M.cellAt j)).2.1
    refine tendsto_atTop.2 fun x => ?_
    obtain ⟨n, hn⟩ := (M.grows.eventually (eventually_ge_atTop x)).exists
    filter_upwards [eventually_ge_atTop (M.startIndex n)] with j hj
    refine hn.trans ?_
    calc
      b n = M.lower (M.cellAt (M.startIndex n)) := (M.cellAt_first n).symm
      _ ≤ _ := hi.monotone hj
  ε := ε
  positive := he
  ratios j := by
    rw [M.cellAt_adjacent]
    obtain ⟨hl, _, h, _⟩ := M.widths (M.cellAt j)
    exact (div_le_iff₀ hl).mp h
  localWidth j := by
    dsimp only
    rw [M.cellAt_adjacent]
    obtain ⟨_, _, _, h, _⟩ := M.widths (M.cellAt j)
    simpa only [one_div] using h
  fineWidth := Eventually.of_forall fun j => by
    dsimp only
    rw [M.cellAt_adjacent]
    exact (M.widths (M.cellAt j)).2.2.2.2.2

/-- Coarse boundaries remain exact edges of the canonical mesh. -/
theorem canonical_contains (he : 0 < ε) (n : ℕ) :
    (M.canonical he).edge (M.startIndex n) = b n :=
  M.cellAt_first n

theorem range_subset_canonical (he : 0 < ε) : range b ⊆ range (M.canonical he).edge := by
  rintro _ ⟨n, rfl⟩
  exact ⟨M.startIndex n, M.canonical_contains he n⟩

end UpperMesh
/-- The exact canonical upper mesh contains the reserve and all required dyadic
and octadic boundaries before widths for individual occupations are selected. -/
theorem exists_canonicalUpperMesh (B E ε : ℝ) (hB : 0 < B) (hE : B < E) (he : 0 < ε) :
    ∃ M : QG.Canonical.RadialDelay.UpperMesh, M.B = B ∧ M.ε = ε ∧ E ∈ range M.edge ∧
      (∀ j : ℕ, E ≤ (2 : ℝ)^j → (2 : ℝ)^j ∈ range M.edge) ∧
      (∀ j : ℕ, 4 * E ≤ (8 : ℝ)^j → (8 : ℝ)^j ∈ range M.edge) := by
  obtain ⟨b, hb, hreserve, hd, hc, ⟨M⟩⟩ := particle_mesh B E ε hB hE he
  have hE' : E ∈ range b := ⟨1, hreserve⟩
  refine ⟨M.canonical he, hb, rfl, M.range_subset_canonical he hE', ?_, ?_⟩
  · intro j hj
    apply M.range_subset_canonical he
    obtain heq | hlt := hj.eq_or_lt
    · rwa [← heq]
    · exact hd j hlt
  · exact fun j hj => M.range_subset_canonical he (hc j hj)

end QG.Scalar.Scattering
