import QG.Approximation.FiniteNets.LineBounds

/-! A single accuracy on the equal-time columns suffices for every interleaving of the finite matrix. No bound on time is required for this step. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {k : ℕ}
namespace Levels

variable (d : Levels k)

theorem bounds : ∃ K, 0 ≤ K ∧ (∀ i, ‖(d.val i : ℂ)‖ ≤ K) ∧
    ∀ ζ i, ‖d.offset ζ i‖ ≤ K := by
  obtain ⟨K,hK⟩ := (Set.finite_range (fun i => ‖(d.val i:ℂ)‖)).bddAbove
  refine ⟨max 2 K,le_max_of_le_left (by norm_num),fun i =>
    le_max_of_le_right (hK (Set.mem_range_self i)),fun ζ i => le_max_of_le_left ?_⟩
  exact (norm_sub_le ..).trans ((add_le_add (heat_bound ζ _) (norm_one (α := ℂ)).le).trans_eq
    (by norm_num))

theorem compare (m : ℕ) {R : ℝ} (hr : 0 ≤ R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {F H : Hilbert} {A : Snapshot F} {B : Snapshot H}
      {f : Fin k → F.E} {v : Fin k → H.E} {U : Unitary F H}
      {L : Set Label} {n : ℕ} {δ : ℝ}, 0 ≤ δ →
      (∀ i, A.ReadyAt (f i)) → (∀ i, B.ReadyAt (v i)) →
      (∀ u, Pack L n u → ∀ i, Coupled δ R (U (A.act u (f i))) (B.act u (v i))) →
      ∀ (w : List ProductLetter), w.length ≤ m → (∀ l ∈ w, Accepts L l) →
        ∀ u : List Pulse, Pack L (n - w.length) u → w.length ≤ n →
        Coupled δ M (U (A.act u (d.run A f w))) (B.act u (d.run B v w)) := by
  obtain ⟨K,hK,hv₀,ht⟩ := d.bounds
  induction m with
  | zero =>
    refine ⟨R,hr,?_⟩
    intro F H A B f v U L n δ _ _ _ h w hw _ u hu _
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)] at hu ⊢
    exact h u hu _
  | succ m ih =>
    obtain ⟨M,hM,hm⟩ := ih
    have hC := lineCost_nonneg (k := k) hK hr hM
    refine ⟨M + lineCost k K R M,add_nonneg hM hC,?_⟩
    intro F H A B f v U L n δ hδ hf hv h w hw hb u hu hn
    have hmo : M ≤ M + lineCost k K R M := le_add_of_nonneg_right hC
    cases w with
    | nil => exact (hm hδ hf hv h [] (Nat.zero_le m) hb u hu hn).mono hδ hmo
    | cons l w =>
      have hl := hb l List.mem_cons_self
      have hw' := hm hδ hf hv h w (Nat.le_of_succ_le_succ hw)
        (fun _ hi => hb _ (List.mem_cons_of_mem l hi))
      have hu' := hu.1
      rw [List.length_cons] at hn hu'
      have hw0 := hw' [] (empty_pack ..) (by omega)
      have hw1 := hw' u ⟨by omega,hu.2⟩ (by omega)
      have hw2 (a : Pulse) (ha : a.label ∈ L) :
          Coupled δ M (U (A.act u (A.act [a] (d.run A f w))))
            (B.act u (B.act [a] (d.run B v w))) := by
        rw [← Snapshot.act_append, ← Snapshot.act_append]
        refine hw' _ ⟨by simp only [List.length_append,List.length_singleton]; omega,?_⟩ (by omega)
        intro b h'
        rcases List.mem_append.mp h' with hi|hi
        · exact hu.2 b hi
        exact List.mem_singleton.mp hi ▸ ha
      cases l with
      | generator =>
        rw [run,run]
        exact (lineSum_coupled hδ hv₀ hf hv (h _ (empty_pack ..)) (h u ⟨by omega,hu.2⟩)
          hw0).mono hδ (le_add_of_nonneg_left hM)
      | time ζ =>
        rw [run,run, ((d.ready hf w).add (lineSum_ready hf).1).2,
          ((d.ready hv w).add (lineSum_ready hv).1).2, map_add]
        exact hw1.add (lineSum_coupled hδ (ht ζ) hf hv (h _ (empty_pack ..))
          (h u ⟨by omega,hu.2⟩) hw0)
      | displacement z => exact (hw2 (.move z) hl).mono hδ hmo
      | field z => exact (hw2 (.field z) hl).mono hδ hmo

end Levels
end QG.Approximation
