import QG.Scalar.Scattering.Collision.Mixed.ScalarParity
import QG.Scalar.Scattering.Collision.Occupation.Relabel

/-! Permutation invariance of the physical mixed pair compression. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

theorem mixedPair_perm (i : Spins 2) (σ : Equiv.Perm (Fin 2)) :
    mixedPair (i ∘ σ) ↔ mixedPair i := by
  simpa only [mixedPairOccupation_two] using mixedPairOccupation_perm i σ

private theorem mixedPair_lead_spec {i : Spins 2} (hi : mixedPair i) (l : Fin 2) :
    i l = sc ↔ l = lead i := by
  rcases hi with hi | hi
  · have hlead : lead i = 0 := by simp [lead, hi.2]
    fin_cases l <;> simp [hlead, hi.1, hi.2]
  · have hlead : lead i = 1 := by simp [lead, hi.1, hi.2]
    fin_cases l <;> simp [hlead, hi.1, hi.2]

theorem mixedPair_lead_perm {i : Spins 2} (hi : mixedPair i) (σ : Equiv.Perm (Fin 2)) :
    σ (lead (i ∘ σ)) = lead i := by
  apply (mixedPair_lead_spec hi _).mp
  exact (mixedPair_lead_spec ((mixedPair_perm i σ).mpr hi) _).mpr rfl

theorem mixedPair_pairCos_perm (p q : Shell 2) {i j : Spins 2}
    (hi : mixedPair i) (hj : mixedPair j) (σ τ : Equiv.Perm (Fin 2)) :
    pairCos (p ∘ σ) (q ∘ τ) (i ∘ σ) (j ∘ τ) = pairCos p q i j := by
  simp only [pairCos, Function.comp_apply, total_perm, mixedPair_lead_perm hi,
    mixedPair_lead_perm hj]

private theorem mixedPair_not_allScalar {i : Spins 2} (hi : mixedPair i) : ¬allScalar i := by
  intro h
  rcases hi with hi | hi
  · exact hi.2 (h 1)
  · exact hi.1 (h 0)

/-- The sector compression keeps exactly the mixed-to-mixed entries. -/
def mixedPairKernel (A : CollisionData) (c : Constants) (adjusted : Bool) : KernelRS 2 2 :=
  fun p q i j => if mixedPair i ∧ mixedPair j then pairKernel A c adjusted p q i j else 0

theorem mixedPairKernel_permutation (A : CollisionData) (c : Constants) (adjusted : Bool) :
    PermutationKernel (mixedPairKernel A c adjusted) := by
  intro σ τ p q i j
  unfold mixedPairKernel
  simp only [mixedPair_perm]
  by_cases h : mixedPair i ∧ mixedPair j
  · simp only [h]
    have h₀ := mixedPair_not_allScalar h.1
    have h₁ := mixedPair_not_allScalar ((mixedPair_perm i σ).mpr h.1)
    simp only [pairKernel, total_perm, mixedPair_pairCos_perm p q h.1 h.2 σ τ,
      h₀, h₁, false_and, ite_false, mixedPair_perm, treeEntry_permutation c 2 2 σ τ]
  · simp [h]

end QG.Scalar.Scattering
