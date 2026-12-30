import QG.Approximation.Regulators.PolynomialWidth
import QG.Oscillator.CoefficientScale

/-! Work on the compact box with the total jet list itself. Coefficient continuity is needed only for the collected phase polynomial. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator QG.Spectral

variable {H : Hilbert} {n k : ℕ} {hbar : ℝ} (hh : 0 < hbar)
    (U : H.E ≃ₗᵢ[ℂ] Osc n)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]

theorem compact_order (q : X → SymbolPoly n) (hd : ∀ x, ∀ a ∈ q x, a.2.length ≤ 2*k)
    (hc : SymbolFamily (fun x => symbol (q x))) (x₀ : X) :
    ∃ w C, 0 ≤ C ∧ ∀ x, EntryOrder w k C (coreEntry hh U (polyQuant hbar (q x))) := by
  obtain ⟨w,hw⟩ := polynomial_width hh U (2*k)
  obtain ⟨D,hD,_,_,h⟩ := coefficient_scale hh U k q hd hc
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hD.continuousOn
  obtain ⟨K,hK,hf⟩ := polyQuant_norm_bound hh U k
  let C := max 0 M + K * coeffNorm (q x₀)
  have h₀ : 0 ≤ C := add_nonneg (le_max_left _ _) (mul_nonneg hK.le (coeffNorm_nonneg _))
  refine ⟨w,C,h₀,fun x => ⟨h₀,?_,column_order hh U ?_⟩⟩
  · rw [polyQuant_eq_weyl]
    exact hw _ (symbol_degree (hd x))
  intro p
  have hh' : D (x,x₀) ≤ max 0 M :=
    (le_abs_self _).trans (((Real.norm_eq_abs _).symm.le.trans (hM _ (mem_univ _))).trans
      (le_max_right _ _))
  unfold C
  rw [add_mul]
  exact (norm_le_norm_sub_add _ (core hh U (polyQuant hbar (q x₀) p))).trans
    (add_le_add ((h x x₀ p).trans (mul_le_mul_of_nonneg_right hh' (norm_nonneg _)))
      (hf _ (hd x₀) p))

end QG.Approximation
