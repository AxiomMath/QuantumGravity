import QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport
import QG.Scalar.Scattering.Collision.Angular.PairHardCoarea
import QG.Scalar.Scattering.Collision.Angular.PairHardTensor

/-! Uniform hard tree bounds for the angular product in the soft column. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel

open private fastFive_mem_of_smooth_ne_zero from QG.Scalar.Scattering.Trees.Vertices.FastFiveSupport

/-- The normalized tree entry is uniformly bounded on the conserving hard
support, allowing permutations of the incoming legs. -/
theorem softTree_entry_price {c : Constants} {U V : Set (Shell 2)} (hUV : Hard U V) :
    ∃ C ≥ (0 : ℝ), ∀ p ∈ permutedShellSet U, ∀ q ∈ V,
      total p = total q → ∀ i j, ‖treeEntry c p q i j / 2‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := pairHard_tree_bound c (hard_permutedShellSet hUV)
  refine ⟨C, hC, fun p hp q hq htotal i j => ?_⟩
  have hq' : q ∈ permutedShellSet V := ⟨Equiv.refl _, hq⟩
  exact hbound p hp q hq' (by rw [signedLegs_sum_eq, htotal, sub_self]) i j

/-- One bound controls the conserving tree entry times the symmetrized
incoming packet throughout the smooth packet family. -/
theorem softTree_price {c : Constants} {U V : Set (Shell 2)} (hUV : Hard U V)
    {F : Set (Sector 2)} (hF : SmoothPackets c F U) :
    ∃ C ≥ (0 : ℝ), ∀ u ∈ F, ∀ q ∈ V, ∀ p : Shell 2,
      total p = total q → ∀ i j, ‖treeEntry c p q i j / 2 * symmetrize u p i‖ ≤ C := by
  obtain ⟨T, hT, htree⟩ := softTree_entry_price (c := c) hUV
  obtain ⟨B, hB⟩ := hF.2 0
  let M := max B 0
  have hM : 0 ≤ M := le_max_right _ _
  have hsize (u : Sector 2) (hu : u ∈ F) (p : Shell 2) (i : Spins 2) : ‖u p i‖ ≤ M :=
    (by simpa only [norm_iteratedFDeriv_zero] using hB u hu i p : ‖u p i‖ ≤ B).trans
      (le_max_left _ _)
  have hsym (u : Sector 2) (hu : u ∈ F) (p : Shell 2) (i : Spins 2) :
      ‖symmetrize u p i‖ ≤ M := by
    have hfact : 0 < ((2 : ℕ).factorial : ℝ) := by norm_num
    rw [symmetrize, norm_div, Complex.norm_natCast, div_le_iff₀ hfact]
    calc
      _ ≤ ∑ _σ : Equiv.Perm (Fin 2), M :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => hsize u hu (p ∘ σ) (i ∘ σ))
      _ = _ := by simp [Fintype.card_perm, mul_comm]
  refine ⟨T * M, mul_nonneg hT hM, fun u hu q hq p htotal i j => ?_⟩
  by_cases hp : p ∈ permutedShellSet U
  · rw [norm_mul]
    exact mul_le_mul (htree p hp q hq htotal i j) (hsym u hu p i) (norm_nonneg _) hT
  · have hzero (σ : Equiv.Perm (Fin 2)) : u (p ∘ σ) (i ∘ σ) = 0 := by
      by_contra hne
      exact hp ⟨σ, fastFive_mem_of_smooth_ne_zero hUV.1.isClosed hF hu hne⟩
    simpa only [symmetrize, hzero, Finset.sum_const_zero, zero_div, mul_zero, norm_zero]
      using mul_nonneg hT hM

end QG.Scalar.Scattering
