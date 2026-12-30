import QG.Approximation.Symbols.Frames

/-! Orthogonal projection in the exact normalization of the exposition. -/

noncomputable section
open Filter Set Submodule
open scoped InnerProductSpace Topology
namespace QG.Approximation
open ScalarModel

variable {g s : ℕ}

def reconstruct (B : Resolution g s) (u : Slice) : Slice :=
  ∑ i, B.project u i • B.frame i

theorem reconstruct_mem (B : Resolution g s) (u : Slice) :
    reconstruct B u ∈ B.modes.span g s := by
  rw [← B.initial]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (subset_span (mem_range_self i))

theorem orthogonal_error (B : Resolution g s) (u v : Slice) (hv : v ∈ B.modes.span g s) :
    ⟪inL2 v, inL2 (u - reconstruct B u)⟫_ℝ = 0 := by
  rw [← B.initial] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [map_sub, inner_sub_right, reconstruct, map_sum, inner_sum]
    simp_rw [map_smul, real_inner_smul_right, ← flat_eq_inner, B.ortho]
    simp [Resolution.project]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, inner_add_left, ha, hb, zero_add]
  | smul r v _ h => rw [map_smul, real_inner_smul_left, h, mul_zero]

theorem best_approximation (B : Resolution g s) (u v : Slice) (hv : v ∈ B.modes.span g s) :
    ‖inL2 (u - reconstruct B u)‖ ≤ ‖inL2 (u - v)‖ := by
  have ho := orthogonal_error B u (reconstruct B u - v)
    ((B.modes.span g s).sub_mem (reconstruct_mem B u) hv)
  have he : ⟪inL2 (u - v), inL2 (u - reconstruct B u)⟫_ℝ =
      ‖inL2 (u - reconstruct B u)‖ ^ 2 := by
    conv_lhs => lhs; rw [← sub_add_sub_cancel u (reconstruct B u) v, map_add]
    rw [inner_add_left, ho, add_zero, real_inner_self_eq_norm_sq]
  have h := (le_abs_self _).trans
    (abs_real_inner_le_norm (inL2 (u - v)) (inL2 (u - reconstruct B u)))
  rw [he] at h
  nlinarith [norm_nonneg (inL2 (u - v))]

theorem project_inner (B : Resolution g s) (u v : Slice) :
    ⟪B.project u, B.project v⟫_ℝ = flat (reconstruct B u) v := by
  rw [PiLp.inner_apply, flat_eq_inner, reconstruct, map_sum, sum_inner]
  simp_rw [Real.inner_apply, map_smul, real_inner_smul_left, ← flat_eq_inner]
  rfl

theorem project_inner_error (B : Resolution g s) (u v : Slice) :
    |⟪B.project u, B.project v⟫_ℝ - flat u v| ≤
      ‖inL2 (u - reconstruct B u)‖ * ‖inL2 v‖ := by
  rw [project_inner, abs_sub_comm, flat_eq_inner, flat_eq_inner, ← inner_sub_left, ← map_sub]
  exact abs_real_inner_le_norm _ _

theorem span_mono_counts (m : Modes) {a b : ℕ} (hg : g ≤ a) (hs : s ≤ b) :
    m.span g s ≤ m.span a b := by
  rw [modes_span, modes_span]
  exact sup_le_sup (map_mono (span_mono (image_mono (Iio_subset_Iio hg))))
    (map_mono (span_mono (image_mono (Iio_subset_Iio hs))))

theorem dense_prefixes (m : Modes) :
    Dense (⋃ n : ℕ, (m.span n n : Set Slice)) := by
  have capture {V : Type} [AddCommGroup V] [Module ℝ V] (f : ℕ → V)
      {v : V} (hv : v ∈ span ℝ (range f)) : ∃ n : ℕ, v ∈ span ℝ (f '' Iio n) := by
    have he : range f = ⋃ n : ℕ, f '' Iio n := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact mem_iUnion.mpr ⟨i+1, i, Nat.lt_succ_self _, rfl⟩
      · exact fun hx => iUnion_subset (fun n => image_subset_range f (Iio n)) hx
    rw [he, span_iUnion] at hv
    exact (mem_iSup_of_directed _ (Monotone.directed_le fun _ _ h =>
      span_mono (image_mono (Iio_subset_Iio h)))).mp hv
  apply (m.fullG.prod m.fullS).mono
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  obtain ⟨g, hg⟩ := capture m.tensor hx
  obtain ⟨s, hs⟩ := capture m.scalar hy
  refine mem_iUnion.mpr ⟨max g s, span_mono_counts m (le_max_left g s) (le_max_right g s) ?_⟩
  rw [modes_span]
  exact mem_sup.mpr ⟨tensorSlot x, ⟨x, hg, rfl⟩, scalarSlot y, ⟨y, hs, rfl⟩, by
    simp [tensorSlot, scalarSlot]⟩

/-- A single count threshold for an entire compact family of shapes and
labels. The two projections need only share the indicated nested spans. -/
theorem compact_projection {Θ : Type} [TopologicalSpace Θ] [CompactSpace Θ]
    (m : Θ → Modes) (B : ∀ g s, Θ → Resolution g s)
    (hB : ∀ g s t, (B g s t).modes = m t)
    (hc : ∀ n i, Continuous (fun t => inL2 ((B n n t).frame i)))
    (K : Set Slice) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ g s, N ≤ g → N ≤ s → ∀ t v, v ∈ K →
      ‖inL2 (v - reconstruct (B g s t) v)‖ < ε := by
  let U (n : ℕ) := {p : Θ × Slice | ‖inL2 (p.2 - reconstruct (B n n p.1) p.2)‖ < ε}
  have ho (n : ℕ) : IsOpen (U n) := by
    apply isOpen_lt _ continuous_const
    simp only [map_sub, reconstruct, map_sum, map_smul, Resolution.project,
      WithLp.ofLp_toLp, flat_eq_inner]
    refine Continuous.norm (Continuous.sub (inL2.continuous.comp continuous_snd)
      (continuous_finsetSum _ fun i _ => ?_))
    have h := (hc n i).comp (continuous_fst (Y := Slice))
    exact (h.inner (𝕜 := ℝ) (inL2.continuous.comp continuous_snd)).smul h
  have hm {n g s : ℕ} (hn : n ≤ g) (hn' : n ≤ s) (t : Θ) (v : Slice)
      (hv : (t,v) ∈ U n) : ‖inL2 (v - reconstruct (B g s t) v)‖ < ε := by
    refine (best_approximation _ _ (reconstruct (B n n t) v) ?_).trans_lt hv
    have h := reconstruct_mem (B n n t) v
    rw [hB] at h ⊢
    exact span_mono_counts _ hn hn' h
  have cover : (univ : Set Θ) ×ˢ K ⊆ ⋃ n, U n := by
    rintro ⟨t, v⟩ _
    have hopen : IsOpen {w : Slice | ‖inL2 (v - w)‖ < ε} :=
      isOpen_lt (by fun_prop) continuous_const
    obtain ⟨w, hw, he⟩ := (dense_prefixes (m t)).exists_mem_open hopen
      ⟨v, by simpa using hε⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨n, (best_approximation (B n n t) v w
      (by rw [hB]; exact hn)).trans_lt he⟩
  obtain ⟨N, hN⟩ := (isCompact_univ.prod hK).elim_directed_cover U ho cover
    (Monotone.directed_le fun _ _ h p hp => hm h h p.1 p.2 hp)
  exact ⟨N, fun g s hg hs t v hv => hm hg hs t v (hN ⟨mem_univ t, hv⟩)⟩

end QG.Approximation
