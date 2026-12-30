import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedMagnetic
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedCharacters
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Completeness of the magnetic components in the original Hilbert norm. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate Matrix Classical

namespace QG.Scalar.Binding.OccupiedMagnetic

open MovingSpinCover (descended continuous_descended)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : VacancySO3 →* (V ≃ₗᵢ[ℂ] V)) (hc : ∀ v, Continuous (fun g => ρ g v))

theorem multiply (l : ℕ) (i k p q : Magnetic l) (v : V) :
    entry ρ hc l i k (entry ρ hc l p q v) =
      if k = p then entry ρ hc l i q v else 0 :=
  entry_on_column ρ hc (column ρ hc l q v) i k p

theorem multiply_other {l l' : ℕ} (hne : l ≠ l') (i k : Magnetic l)
    (p q : Magnetic l') (v : V) :
    entry ρ hc l i k (entry ρ hc l' p q v) = 0 :=
  entry_on_other ρ hc hne (column ρ hc l' q v) i k p

private theorem character_integral (v w : V) (l : ℕ)
    (h : ∀ i : Magnetic l, ⟪w, entry ρ hc l i i v⟫_ℂ = 0) :
    (∫ g, (descended l g).trace * ⟪w, ρ g v⟫_ℂ ∂vacancySO3Haar) = 0 := by
  have hd : (2 * l + 1 : ℂ) ≠ 0 := by
    exact_mod_cast (show 2 * l + 1 ≠ 0 by omega)
  have hint (i : Magnetic l) : Integrable
      (fun g => descended l g i i * ⟪w, ρ g v⟫_ℂ) vacancySO3Haar :=
    (((continuous_descended l).matrix_elem i i).mul (continuous_const.inner (hc v))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_mul]
  rw [integral_finsetSum Finset.univ (fun i _ => hint i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := h i
  rw [entry_apply, inner_smul_right, ← integral_inner (integrable ρ hc l i i v)] at hi
  simp only [inner_smul_right] at hi
  exact (mul_eq_zero.mp hi).resolve_left hd

/-- To recover a vector in a closed span it suffices to recover each
of its magnetic diagonals. The test vector can be arbitrary in the
orthogonal complement, with no invariance assumption on the span. -/
theorem mem_closure (P : Submodule ℂ V) (v : V)
    (h : ∀ l (i : Magnetic l), entry ρ hc l i i v ∈ P) :
    v ∈ P.topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  intro w hw
  have hF : Continuous (fun g => ⟪w, ρ g v⟫_ℂ) := continuous_const.inner (hc v)
  have he := OccupiedCharacters.eq_zero_at_one _ hF
    (fun l => character_integral ρ hc v w l fun i => (P.mem_orthogonal' w).mp hw _ (h l i))
  rw [map_one] at he
  exact he

end QG.Scalar.Binding.OccupiedMagnetic
