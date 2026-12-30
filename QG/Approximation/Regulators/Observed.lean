import QG.Approximation.Regulators.UniformPowers
import QG.Approximation.Regulators.SiteBounds

/-! Recognize a finite oscillator by its polynomial core and common trial vector. Constants depend on the entry and weight bounds and the trial ceiling. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {n g s w u : ℕ} {c C G L hbar κ Δ : ℝ}
    {b : HilbertBasis (Occupation n) ℂ H.E} {r : H.E} {T : Entries n}
    {O : ScalarModel.Oscillator H hbar g s}

structure Observed (b : HilbertBasis (Occupation n) ℂ H.E) (r : H.E)
    (κ Δ : ℝ) (T : Entries n) (O : ScalarModel.Oscillator H hbar g s) : Prop where
  columns : MatrixColumns O.raw b T
  core : IsGraphCore O.raw (Submodule.span ℂ (Set.range b) : Set H.E)
  trial : Cutoffs.Trial O r κ Δ
  phase : Cutoffs.Oriented O.dyn r

theorem uniform_models (b : HilbertBasis (Occupation n) ℂ H.E) (w u : ℕ)
    (hc : 0 < c) (hC : 0 ≤ C) (hG : 0 ≤ G) (hL : 0 ≤ L) (hκ : 0 ≤ κ) (Δ : ℝ) :
    ∃ (B : ℝ) (D : ℕ → ℝ), ∀ {d T O r}, WeightRange w u G L d →
      WeightedOrder w c C d (translateEntries T 1) →
      Observed b r κ Δ T (O : ScalarModel.Oscillator H hbar g s) → ControlledModel b w u B D T O := by
  obtain ⟨D,hD⟩ := uniform_powers b w u hc hC hG hL
  refine ⟨max (C*G+1) (κ + Δ/8),D,?_⟩
  intro d T O r hd ht ho
  have hpos := hκ.trans (bottom_floor ho.trial)
  obtain ⟨S,hs,hp,he⟩ := lift_matrix ho.columns ho.core hpos
  refine ⟨?_,ho.columns,?_,operatorScale S,he,hD hd ht hs hp⟩
  · have hb := (ht.polynomial hd hC hG).translate (t := -1) (c := 1) (by norm_num)
    rw [translateEntries_cancel] at hb
    exact hb.mono le_rfl le_rfl (le_max_left _ _)
  rw [abs_of_nonneg hpos]
  exact ho.trial.cap.trans (le_max_right _ _)

end QG.Approximation
