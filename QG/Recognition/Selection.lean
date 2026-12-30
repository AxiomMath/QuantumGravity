import QG.Registration.Limit
import QG.Recognition.Physical

/-! The diagonal argument selects a length, never a cofinal subfamily of settings. -/

noncomputable section
open Filter TopologicalSpace
open scoped InnerProductSpace Topology
namespace QG.Recognition
open ScalarModel Registration

/-- Use the greatest eligible stage up to the smaller count. A failed initial
threshold is covered by stage zero. The thresholds are uniform over settings. -/
theorem selectStage (G : Grid) (P : ℕ → G.Index → Prop) (hzero : ∀ i, P 0 i)
    (hp : ∀ n, ∀ᶠ i in G.tail, P n i) :
    ∃ N : G.Index → ℕ, Tendsto N G.tail atTop ∧ ∀ i, P (N i) i := by
  classical
  choose r hr using fun n => G.rectangle.mp (hp n)
  let eligible (i : G.Index) (n : ℕ) := n = 0 ∨ r n ≤ min (G.g i) (G.s i)
  let N (i : G.Index) := Nat.findGreatest (eligible i) (min (G.g i) (G.s i))
  refine ⟨N, tendsto_atTop.mpr ?_, ?_⟩
  · intro n
    apply G.rectangle.mpr
    refine ⟨max n (r n), fun i hg hs => ?_⟩
    have hm := le_min hg hs
    exact Nat.le_findGreatest (le_trans (le_max_left _ _) hm)
      (show eligible i n from Or.inr (le_trans (le_max_right _ _) hm))
  · intro i
    have he : eligible i (N i) :=
      Nat.findGreatest_spec (Nat.zero_le _) (show eligible i 0 from Or.inl rfl)
    rcases he with h | h
    · rw [h]
      exact hzero i
    · exact hr _ i (le_min_iff.mp h).1 (le_min_iff.mp h).2

/-- Select a single unitary at each whole setting before testing any word. -/
theorem selectList (G : Grid) (E : G.Index → Hilbert) (H : Hilbert)
    (hE : ∀ i, ¬FiniteDimensional ℂ (E i).E) (hH : ¬FiniteDimensional ℂ H.E)
    (v : ∀ i, ℕ → (E i).E) (w : ℕ → H.E)
    (hg : ∀ j k, Tendsto (fun i => ⟪v i j, v i k⟫_ℂ) G.tail (𝓝 ⟪w j, w k⟫_ℂ)) :
    ∃ J : ∀ i, Unitary (E i) H, ∀ j, Tendsto (fun i => J i (v i j)) G.tail (𝓝 (w j)) := by
  let δ := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let P := fun n i => ∃ J : Unitary (E i) H, ∀ j : Fin n, ‖J (v i j) - w j‖ < δ n
  have hz (i) : P 0 i := ⟨equivOfSeparableInfinite (hE i) hH, fun j => Fin.elim0 j⟩
  have hp (n) : ∀ᶠ i in G.tail, P n i :=
    finiteRegistration (fun i => (E i).E) G.tail (fun _ => inferInstance) (fun _ => inferInstance)
      inferInstance inferInstance inferInstance hE hH n
      (fun i j => v i j) (fun j => w j) (fun j k => hg j k) (δ n) (by unfold δ; positivity)
  obtain ⟨N, ht, hN⟩ := selectStage G P hz hp
  choose J hJ using hN
  refine ⟨J, fun j => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  have he : Tendsto (δ ∘ N) G.tail (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp ht
  filter_upwards [ht.eventually (eventually_ge_atTop (j + 1)), he.eventually_lt_const hε]
    with i hi hie
  rw [dist_eq_norm]
  exact lt_trans (hJ i ⟨j, hi⟩) hie

variable {Z : Type} [AddCommGroup Z] [TopologicalSpace Z] {hbar : ℝ}
    {A : WordNet Z hbar} {H : Hilbert}

def MatchesList (A : WordNet Z hbar) (S : System Z H.E hbar) (J : ∀ i, Unitary (A.H i) H)
    (u : ℕ → Word Z) : Prop :=
  (∀ w, S.column w ∈ closure (Set.range (S.column ∘ u))) ∧
  ∀ j, Tendsto (fun i => J i ((A.S i).column (u j))) A.grid.tail (𝓝 (S.column (u j)))

theorem selectWords [SeparableSpace Z] (S : System Z H.E hbar)
    (hd : ∀ v, Continuous fun z => S.act (.disp z) v)
    (hu : ∀ v, Continuous fun t => S.act (.wait t) v)
    (h : K1 A (Matrix.gram ℂ S.column)) (hE : ∀ i, ¬FiniteDimensional ℂ (A.H i).E)
    (hH : ¬FiniteDimensional ℂ H.E) :
    ∃ (J : ∀ i, Unitary (A.H i) H) (u : ℕ → Word Z), u 0 = [] ∧ MatchesList A S J u := by
  obtain ⟨u, h0, hdense⟩ := denseWords S hd hu
  obtain ⟨J, hJ⟩ := selectList A.grid A.H H hE hH
    (fun i => (A.S i).column ∘ u) (S.column ∘ u) (fun i j => h.pointwise (u i) (u j))
  exact ⟨J, u, h0, hdense, hJ⟩

end QG.Recognition
