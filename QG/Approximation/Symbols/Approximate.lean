import QG.Approximation.Symbols.LayerSymbol
import QG.Approximation.Symbols.NormalizedAxes

/-! Interpolate a full homogeneous shape family simultaneously in the two reflection classes, with arbitrary positive coefficient and price tolerances. -/

noncomputable section
open Filter Set MvPolynomial
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {g s a b d : ℕ} {c : Constants} {P : WeightedAxes} {w : Prices}

theorem LeadingTests.approximate (h : LeadingTests P.direction c w P.modes)
    (hd : 5 ≤ d) {V : Box a b → PhasePoly (g+s)}
    (hv : BoxPolynomial g s V) (hh : ∀ θ, (V θ).IsHomogeneous d)
    (m : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ l : Correction d, permitted m l ∧ expense (w d) l < δ ∧
      ∀ θ, ∃ e : SymbolPoly (g+s), HomogeneousList d e ∧ coeffNorm e < ε ∧
        collected (evaluation (vertices P c (by omega : 2 ≤ d) g s a b) l) θ =
          V θ + symbol e := by
  obtain ⟨T,hT,rfl⟩ := hv.presentable hh
  let v := vertices P c (by omega : 2 ≤ d) g s a b
  have ht : T ∈ affordable (w d) m v := by
    apply by_entries
    intro z
    by_cases hz : T z = 0
    · rw [hz,map_zero]
      exact Submodule.zero_mem _
    exact h d g s a b m hd z (hT z hz).1 _ (hT z hz).2
  let N : ℝ := Fintype.card (Grid d g s)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  obtain ⟨l,hl,he,hf⟩ := (affordable_iff ..).mp ht
    (min δ (ε/(N+1))) (by positivity)
  refine ⟨l,hl,he.trans_le (min_le_left _ _),fun θ =>
    ⟨orderedList (evaluation v l - T) θ,ordered_degree _ _,?_,?_⟩⟩
  · have h₁ := hf.trans_le (min_le_right _ _)
    rw [dist_eq_norm] at h₁
    have h₂ := (lt_div_iff₀' (by positivity : 0 < N+1)).mp h₁
    exact (ordered_bound _ _).trans_lt ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one : N ≤ N+1) (norm_nonneg _)).trans_lt h₂)
  change collected (evaluation v l) θ = collected T θ + collected (evaluation v l - T) θ
  rw [collected_sub,add_sub_cancel]

theorem LeadingTests.correct (h : LeadingTests P.direction c (fun _ _ => 1) P.modes)
    (hd : 5 ≤ d) {U V : Box a b → PhasePoly (g+s)}
    (hu : BoxPolynomial g s U) (hv : BoxPolynomial g s V)
    (hu' : ∀ θ, (U θ).IsHomogeneous d) (hv' : ∀ θ, (V θ).IsHomogeneous d)
    (m : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ l : Correction d, permitted m l ∧ blockPrice l < δ ∧
      ∀ θ, ∃ e : SymbolPoly (g+s), HomogeneousList d e ∧ coeffNorm e < ε ∧
        U θ + collected (evaluation (vertices P c (by omega : 2 ≤ d) g s a b) l) θ =
          V θ + symbol e := by
  obtain ⟨l,hl,hp,he⟩ := h.approximate hd (hv.sub hu)
    (fun θ => (hv' θ).sub (hu' θ)) m hδ hε
  refine ⟨l,hl,(unit_expense l) ▸ hp,fun θ => ?_⟩
  obtain ⟨e,h₁,h₂,h₃⟩ := he θ
  exact ⟨e,h₁,h₂,by rw [h₃,← add_assoc,add_sub_cancel]⟩

end QG.Approximation
