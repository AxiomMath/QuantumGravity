import QG.Witness.ScalarLimits

/-! At each compact sample family an eventual upper bound suffices
for the estimates on varying unbounded insertions. -/

noncomputable section
open Filter TopologicalSpace
open scoped Topology
namespace QG.Witness
open ScalarModel Cutoffs Recognition

variable {ι : Type} {l : Filter ι} {K : ι → Hilbert} {X : ∀ i, Values (K i)}

def WordBounds (l : Filter ι) (X : ∀ i, Values (K i)) : Prop :=
  ∀ n (w : Mixed n) B, IsCompact B → ∃ M : ℝ, ∀ᶠ i in l, ∀ z ∈ B, ‖X i n w z‖ ≤ M

theorem boundsOfRaw {H : Hilbert} {hbar : ℝ} {D : Dynamics H hbar} {Z : Values H}
    {U : ∀ i, Unitary (K i) H} (hz : Runs D Z) (h : RawLimit l U X Z) :
    WordBounds l X := by
  intro n w B hB
  obtain ⟨M,hM⟩ := hB.exists_bound_of_continuousOn (hz.regular n w B hB)
  refine ⟨M+1,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h n w B hB) 1 one_pos] with i hi z hm
  rw [← (U i).norm_map]
  have he := norm_sub_norm_le (U i (X i n w z)) (Z n w z)
  rw [← dist_eq_norm,dist_comm] at he
  linarith [hi z hm,hM z hm]

theorem firstCountableLabel : FirstCountableTopology Label := by
  let _ : FirstCountableTopology TT :=
    (show Topology.IsInducing (fun t : TT => t.val) from ⟨rfl⟩).firstCountableTopology
  infer_instance

set_option synthInstance.maxSize 1024 in
theorem firstCountableSample (n : ℕ) : FirstCountableTopology (Sample n) := by
  let _ := firstCountableLabel
  infer_instance

/-- On a countably generated tail, bounds on compacta give a
common local bound. A failure would be visible on one convergent
sequence of labels together with its limit. -/
theorem localOfCompact [l.IsCountablyGenerated] {T : Type} [TopologicalSpace T]
    [FirstCountableTopology T] (f : ι → T → ℝ)
    (h : ∀ B : Set T, IsCompact B → ∃ M : ℝ, ∀ᶠ i in l, ∀ z ∈ B, f i z ≤ M) (z : T) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ p in l ×ˢ 𝓝 z, f p.1 p.2 ≤ M := by
  by_contra hn
  have bad (n : ℕ) : ∃ᶠ p in l ×ˢ 𝓝 z, (n : ℝ) + 1 < f p.1 p.2 := by
    refine frequently_iff.mpr fun {s} hs => ?_
    by_contra! hh
    exact hn ⟨(n : ℝ)+1,by positivity,mem_of_superset hs fun p hp => hh p hp⟩
  obtain ⟨B,hB⟩ := (l ×ˢ 𝓝 z).exists_antitone_basis
  choose p hp hb using fun n => frequently_iff.mp (bad n) (hB.mem n)
  have ht := hB.tendsto hp
  obtain ⟨M,hM⟩ := h _ (tendsto_snd.comp ht).isCompact_insert_range
  obtain ⟨N,hN⟩ := exists_nat_gt M
  obtain ⟨n,hn',hm⟩ := ((eventually_ge_atTop N).and ((tendsto_fst.comp ht).eventually hM)).exists
  have hu : f (p n).1 (p n).2 ≤ M := hm _ (Set.mem_insert_of_mem _ (Set.mem_range_self n))
  exact (hb n).not_ge (hu.trans (hN.le.trans
    ((Nat.cast_le.mpr hn').trans (le_add_of_nonneg_right zero_le_one))))

theorem WordBounds.localBound [l.IsCountablyGenerated] (h : WordBounds l X)
    {n : ℕ} (w : Mixed n) (z : Sample n) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ p in l ×ˢ 𝓝 z, ‖X p.1 n w p.2‖ ≤ M := by
  let _ := firstCountableSample n
  exact localOfCompact (fun i y => ‖X i n w y‖) (h n w) z

end QG.Witness
