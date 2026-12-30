import QG.Canonical.RadialDelay
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingBandGraph

/-! Finite covers of the binding band by fine cells of the actual upper mesh. -/

noncomputable section

open Filter Set
open QG.Canonical.RadialDelay (UpperMesh)

namespace QG.Scalar.Binding.BindingUpper

/-- The half-open cells of the increasing upper mesh are pairwise disjoint. -/
theorem disjoint (M : UpperMesh) : Pairwise (fun i j => Disjoint (M.cell i) (M.cell j)) := by
  have hdisj {i j : ℕ} (h : i < j) : Disjoint (M.cell i) (M.cell j) := by
    refine Set.disjoint_left.mpr fun x hi hj => ?_
    exact (not_le_of_gt hi.2) ((M.ordered.monotone (Nat.succ_le_of_lt h)).trans hj.1)
  intro i j h
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact hdisj hlt
  · exact (hdisj hgt).symm

private theorem exists_cell (M : UpperMesh) {e : ℝ} (he : M.edge 0 ≤ e) :
    ∃ j, e ∈ M.cell j := by
  obtain ⟨n, _, hn⟩ := exists_lt_of_tendsto_atTop M.unbounded 0 e
  have hex : ∃ n, e < M.edge n := ⟨n,hn⟩
  have hupper := Nat.find_spec hex
  have hzero : Nat.find hex ≠ 0 := fun h => (not_lt_of_ge he) (h ▸ hupper)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hzero
  refine ⟨j, le_of_not_gt (Nat.find_min hex ?_), ?_⟩
  · rw [hj]
    exact Nat.lt_succ_self j
  · simpa only [hj, Nat.succ_eq_add_one] using hupper

/-- At high mass a finite collection of fine upper cells covers the binding
band, with one width bound for all cells in the collection. -/
theorem cover (M : UpperMesh) :
    ∀ᶠ m : ℝ in atTop, ∃ s : Finset ℕ,
      (∀ e ∈ BindingMesh.bandHull (m / 2) (2 * m), ∃ j ∈ s, e ∈ M.cell j) ∧
      ∀ j ∈ s, M.edge (j+1) - M.edge j ≤ Real.exp (-((m/4)^16)) := by
  obtain ⟨J,hFine⟩ := eventually_atTop.mp M.fineWidth
  filter_upwards [eventually_ge_atTop (4 * max (M.edge J) 1)] with m hm
  have hlow : M.edge J ≤ m / 4 := by linarith [le_max_left (M.edge J) (1 : ℝ)]
  have hone : 1 ≤ m / 4 := by linarith [le_max_right (M.edge J) (1 : ℝ)]
  have hfloor : m / 4 ≤ (⌊m / 2⌋₊ : ℝ) := by
    linarith [Nat.lt_floor_add_one (m / 2)]
  obtain ⟨n, _, hn⟩ :=
    exists_lt_of_tendsto_atTop M.unbounded 0 ((⌊2 * m⌋₊ : ℝ) + 1)
  classical
  let s := (Finset.range n).filter fun j => J ≤ j ∧ m / 4 ≤ M.edge (j + 1)
  refine ⟨s, ?_, ?_⟩
  · intro e he
    have hlo : m / 4 ≤ e := hfloor.trans he.1
    have hhi : e < M.edge n := he.2.trans hn
    obtain ⟨j, hj⟩ := exists_cell M ((M.ordered.monotone (Nat.zero_le J)).trans (hlow.trans hlo))
    have hJn : J ≤ j := by
      by_contra! h
      exact (not_lt_of_ge ((M.ordered.monotone (Nat.succ_le_of_lt h)).trans (hlow.trans hlo))) hj.2
    have hjn : j < n :=
      lt_of_not_ge fun h => (not_lt_of_ge ((M.ordered.monotone h).trans hj.1)) hhi
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjn, hJn, hlo.trans hj.2.le⟩, hj⟩
  · intro j hjs
    obtain ⟨_,hJ,hu⟩ := Finset.mem_filter.mp hjs
    refine (hFine j hJ).trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
    calc
      (m / 4) ^ (16 : ℕ) ≤ (1 + M.edge (j + 1)) ^ (16 : ℕ) :=
        pow_le_pow_left₀ (zero_le_one.trans hone) (by linarith) _
      _ ≤ (1 + M.edge (j + 1)) ^ (501 : ℕ) := pow_le_pow_right₀ (by linarith) (by decide)
      _ ≤ Real.exp ((1 + M.edge (j + 1)) ^ (501 : ℕ)) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

/-- The uniform fine-cell width bound is eventually smaller than every
fixed inverse power of the band parameter. -/
theorem rapid (N : ℝ) : ∀ᶠ m : ℝ in atTop, Real.exp (-((m/4)^16)) ≤ m ^ (-N) := by
  have hDecay := (isLittleO_exp_neg_mul_rpow_atTop
    (a := (1 / 4 : ℝ)) (by norm_num) (-N)).eventuallyLE
  filter_upwards [eventually_ge_atTop (4 : ℝ), hDecay] with m hm h
  have hm₀ : 0 ≤ m := by linarith
  have hpow : m / 4 ≤ (m / 4) ^ (16 : ℕ) :=
    le_self_pow₀ (by linarith) (by decide)
  calc
    _ ≤ Real.exp (-(1 / 4 : ℝ) * m) := by
      rw [show -(1 / 4 : ℝ) * m = -(m / 4) by ring]
      exact Real.exp_le_exp.mpr (neg_le_neg hpow)
    _ ≤ m ^ (-N) := by
      simpa only [Real.norm_of_nonneg (Real.exp_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg hm₀ _)] using h

end QG.Scalar.Binding.BindingUpper
