import QG.ScalarModel.WickField
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Data.Nat.Choose.Sum

noncomputable section
open Finset
open scoped Classical
namespace QG.Boson
open ScalarModel

private theorem alternating_subsets (u : Fin 3 → Fin 3) :
    (∑ s ∈ (univ : Finset (Fin 3)).powerset,
      if ∀ i, u i ∈ s then (-1 : ℂ) ^ (3 - s.card) else 0) =
      if Function.Surjective u then 1 else 0 := by
  let R := (univ : Finset (Fin 3)).image u
  have hsubset (s : Finset (Fin 3)) : (∀ i, u i ∈ s) ↔ R ⊆ s := by
    simp [R, Finset.image_subset_iff]
  have hr : R = univ ↔ Function.Surjective u := by
    simp [R, Finset.eq_univ_iff_forall, Function.Surjective]
  simp_rw [hsubset]
  rw [← sum_filter]
  have hcompl : (∑ s ∈ ((univ : Finset (Fin 3)).powerset.filter (R ⊆ ·)),
      (-1 : ℂ) ^ (3 - s.card)) = ∑ t ∈ Rᶜ.powerset, (-1 : ℂ) ^ t.card := by
    refine Finset.sum_bij (fun s _ => sᶜ) ?_ ?_ ?_ ?_
    · intro s hs
      exact mem_powerset.mpr (compl_subset_compl.mpr (mem_filter.mp hs).2)
    · intro s _ t _ h
      exact compl_injective h
    · intro t ht
      refine ⟨tᶜ, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), ?_⟩, compl_compl t⟩
      exact le_compl_iff_le_compl.mp (mem_powerset.mp ht)
    · intro s _
      rw [Finset.card_compl]
      rfl
  rw [hcompl]
  have hzero :
      (∑ t ∈ Rᶜ.powerset, (-1 : ℂ) ^ t.card) = if Rᶜ = ∅ then 1 else 0 := by
    exact_mod_cast (sum_powerset_neg_one_pow_card (x := Rᶜ))
  simp only [hzero, compl_eq_empty_iff, hr]

section Symmetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

def symmetrizedTrilinear (L : ContinuousMultilinearMap ℂ (fun _ : Fin 3 => E) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin 3 => E) ℂ :=
  ∑ σ : Equiv.Perm (Fin 3), L.domDomCongr σ

theorem symmetrizedTrilinear_apply (L : ContinuousMultilinearMap ℂ (fun _ : Fin 3 => E) ℂ)
    (v : Fin 3 → E) :
    symmetrizedTrilinear L v = ∑ σ : Equiv.Perm (Fin 3), L (v ∘ σ) := by
  simp only [symmetrizedTrilinear, _root_.sum_apply,
    ContinuousMultilinearMap.domDomCongr_apply]
  rfl

theorem cube_alternating (L : ContinuousMultilinearMap ℂ (fun _ : Fin 3 => E) ℂ)
    (v : Fin 3 → E) :
    (∑ s ∈ (univ : Finset (Fin 3)).powerset,
      (-1 : ℂ) ^ (3 - s.card) * L (fun _ => ∑ i ∈ s, v i)) =
      symmetrizedTrilinear L v := by
  classical
  have hsum (s : Finset (Fin 3)) :
      L (fun _ => ∑ i ∈ s, v i) = ∑ u : Fin 3 → Fin 3,
        if ∀ i, u i ∈ s then L (v ∘ u) else 0 := by
    rw [L.map_sum_finset (fun _ i => v i) (fun _ => s), ← sum_filter]
    congr 1
    ext u
    simp [Fintype.mem_piFinset]
  simp_rw [hsum, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  have hterm (u : Fin 3 → Fin 3) :
      (∑ s ∈ (univ : Finset (Fin 3)).powerset,
        if ∀ i, u i ∈ s then (-1 : ℂ) ^ (3 - s.card) * L (v ∘ u) else 0) =
        if Function.Surjective u then L (v ∘ u) else 0 := by
    calc
      _ = ∑ s ∈ (univ : Finset (Fin 3)).powerset,
          (if ∀ i, u i ∈ s then (-1 : ℂ) ^ (3 - s.card) else 0) * L (v ∘ u) := by
        exact Finset.sum_congr rfl fun s _ => by rw [ite_mul, zero_mul]
      _ = _ := by
        rw [← Finset.sum_mul, alternating_subsets]
        split <;> simp
  simp_rw [hterm, symmetrizedTrilinear_apply]
  rw [← sum_filter]
  symm
  refine Finset.sum_bij (fun σ _ => (σ : Fin 3 → Fin 3)) ?_ ?_ ?_ ?_
  · intro σ _
    exact mem_filter.mpr ⟨mem_univ _, σ.surjective⟩
  · intro σ _ τ _ he
    exact Equiv.ext (congrFun he)
  · intro u hu
    have hsurj := (mem_filter.mp hu).2
    exact ⟨Equiv.ofBijective u ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩,
      mem_univ _, rfl⟩
  · intro _ _
    rfl

end Symmetric

def symbolUnit (a : Component) : Fibre := Pi.single a 1

theorem symbolUnit_norm_le (a : Component) : ‖symbolUnit a‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonempty (symbolUnit a)).mpr
  intro b
  by_cases h : b = a <;> simp [symbolUnit, h]

theorem symbol_basis_expansion (L : ContinuousMultilinearMap ℂ (fun _ : Fin 3 => Fibre) ℂ)
    (v : Fin 3 → Fibre) :
    L v = ∑ a : Spins 3, L (fun j => symbolUnit (a j)) * ∏ j, v j (a j) := by
  have h (j : Fin 3) : (∑ a, v j a • symbolUnit a) = v j := by
    funext b
    simp [Finset.sum_apply, symbolUnit, Pi.single_apply, mul_ite]
  calc
    _ = L (fun j => ∑ a, v j a • symbolUnit a) := by simp_rw [h]
    _ = _ := by
      rw [L.map_sum (fun j a => v j a • symbolUnit a)]
      exact Finset.sum_congr rfl fun a _ => by rw [L.map_smul_univ]; exact mul_comm _ _

end QG.Boson
