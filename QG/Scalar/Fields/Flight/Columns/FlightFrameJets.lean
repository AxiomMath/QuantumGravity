import QG.Scalar.Geometry.Dirichlet.StrongSlot

/-! Compact bounds on the bounded and square-integrable gradient jets of a scalar slot. -/

noncomputable section

open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem flight_frame_jets {E : Type*} [TopologicalSpace E] {K : Set E} (hK : IsCompact K)
    {f : E → Function3}
    (h : ∀ l : List Axis, ∃ u : E → ScalarCompletion 2, ContinuousOn u K ∧ ∀ t ∈ K,
      spatialDerivative (f t) l = ⇑(scalarDerivativeBCF [] (by simp) (u t))) :
    ∃ B ≥ (0:ℝ), ∀ t ∈ K, ∀ (i : Axis) (l : List Axis), l.length ≤ 10 →
      let g := spatialDerivative (partialD (f t) i) l
      (∀ x, ‖g x‖ ≤ B) ∧ MemLp g 2 volume ∧ lpNorm g 2 volume ≤ B := by
  classical
  have hword (j : Axis) (l : List Axis) :
      ∃ B ≥ (0 : ℝ), ∀ t ∈ K,
        let g := spatialDerivative (f t) (j :: l)
        (∀ x, ‖g x‖ ≤ B) ∧ MemLp g 2 volume ∧ lpNorm g 2 volume ≤ B := by
    obtain ⟨u, hu, hrep⟩ := h l
    let p := fun t => (scalarDerivativeBCF [j] (by simp) (u t), u t)
    have hp : ContinuousOn p K :=
      ((scalarDerivativeBCF [j] (by simp)).continuous.comp_continuousOn hu).prodMk hu
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hp
    refine ⟨max 0 C, le_max_left _ _, ?_⟩
    intro t ht
    have hpt := (hC t ht).trans (le_max_right 0 C)
    have he : spatialDerivative (f t) (j :: l) = ⇑(scalarDerivativeBCF [j] (by simp) (u t)) := by
      change partialD (spatialDerivative (f t) l) j = _
      rw [hrep t ht, scalarDerivativeBCF_partialD]
    dsimp only
    rw [he]
    have hae := scalarDerivativeBCF_ae_L2 [j] (by simp) (by simp) (u t)
    refine ⟨fun x => ((p t).1.norm_coe_le_norm x).trans
      ((norm_fst_le (p t)).trans hpt), (Lp.memLp _).ae_eq hae.symm, ?_⟩
    rw [← toReal_eLpNorm, eLpNorm_congr_ae hae, ← Lp.norm_def]
    exact (scalarDerivativeL2_bound [j] (by simp) (by simp) (u t)).trans
      ((norm_snd_le (p t)).trans hpt)
  choose C hC₀ hC using fun q : Axis × Orders 10 => hword q.1 (List.ofFn q.2.2)
  refine ⟨∑ q, C q, Finset.sum_nonneg (fun q _ => hC₀ q), ?_⟩
  intro t ht i l hl g
  have happ : g = spatialDerivative (f t) (l ++ [i]) := by
    simp only [g, spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil]
  obtain ⟨j, tail, he⟩ := List.exists_cons_of_ne_nil (l := l ++ [i]) (by simp)
  have htail : tail.length ≤ 10 := by
    have hlen := congrArg List.length he
    simp at hlen
    omega
  let q : Axis × Orders 10 := (j, ⟨⟨tail.length, by omega⟩, tail.get⟩)
  have hq : List.ofFn q.2.2 = tail := List.ofFn_get tail
  have hCq : C q ≤ ∑ r, C r := Finset.single_le_sum (fun r _ => hC₀ r) (Finset.mem_univ q)
  have hg := hC q t ht
  dsimp only at hg
  rw [hq] at hg
  rw [happ, he]
  exact ⟨fun x => (hg.1 x).trans hCq, hg.2.1, hg.2.2.trans hCq⟩

end QG.Scalar.Fields
