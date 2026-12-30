import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularInverse

/-! The orbit normalization of the annular extension and its exact
relation to the ordinary Fock symmetrizer. -/

noncomputable section
open Set
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel
open private trialBlockPerm trialBlockPerm_append trialSortedPermutations trialSortedPermutations_block
  trialSortedPermutations_map trialAnnularSpinAppend from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularExtension

private theorem trialBlockPerm_injective (p q : ℕ) :
    Function.Injective (fun a : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) =>
      trialBlockPerm a.1 a.2) := by
  intro a b h
  let e : Fin p ⊕ Fin q ≃ Fin (p+q) := finSumFinEquiv
  have he : Equiv.sumCongr a.1 a.2 = Equiv.sumCongr b.1 b.2 :=
    (Equiv.permCongr e).injective h
  apply Prod.ext
  · apply Equiv.ext
    intro i
    apply Sum.inl.inj (β := Fin q)
    simpa [Equiv.sumCongr] using (Equiv.congr_fun he (Sum.inl i))
  · apply Equiv.ext
    intro i
    apply Sum.inr.inj (α := Fin p)
    simpa [Equiv.sumCongr] using (Equiv.congr_fun he (Sum.inr i))

private theorem trialBlockPerm_sorted {p q : ℕ} {V : Set Space3} {k : Shell (p+q)}
    (hk : k ∈ trialActivePattern V (trialAnnularPattern p q))
    (ρ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q)) :
    trialBlockPerm ρ τ ∈ trialSortedPermutations V k := by
  let a := trialAnnularAppend p q
  let z := a.symm k
  have hz : z ∈ trialLegSet V p ×ˢ trialLegSet Vᶜ q := by
    rw [← trialAnnularAppend_preimage]
    change a (a.symm k) ∈ trialActivePattern V (trialAnnularPattern p q)
    rwa [a.apply_symm_apply]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  have he : a (z.1 ∘ ρ, z.2 ∘ τ) = k ∘ trialBlockPerm ρ τ := by
    rw [trialAnnularAppend_apply, ← trialBlockPerm_append, ← trialAnnularAppend_apply]
    exact congrArg (· ∘ trialBlockPerm ρ τ) (a.apply_symm_apply k)
  rw [← he]
  change (z.1 ∘ ρ, z.2 ∘ τ) ∈ a ⁻¹' trialActivePattern V (trialAnnularPattern p q)
  rw [trialAnnularAppend_preimage]
  exact ⟨fun i => hz.1 (ρ i), fun i => hz.2 (τ i)⟩

private theorem trialSortedPermutations_card {p q : ℕ} {V : Set Space3} {k : Shell (p+q)}
    (hk : (trialSortedPermutations V k).Nonempty) :
    (trialSortedPermutations V k).card = p.factorial * q.factorial := by
  obtain ⟨π, hπ⟩ := hk
  have hπ' := (Finset.mem_filter.mp hπ).2
  have hmap := congrArg Finset.card (trialSortedPermutations_map V k π)
  rw [Finset.card_map] at hmap
  rw [← hmap]
  let f : Equiv.Perm (Fin p) × Equiv.Perm (Fin q) ↪ Equiv.Perm (Fin (p+q)) :=
    ⟨fun a => trialBlockPerm a.1 a.2, trialBlockPerm_injective p q⟩
  have he : trialSortedPermutations V (k ∘ π) = Finset.univ.map f := by
    ext σ
    constructor
    · intro h
      obtain ⟨ρ, τ, rfl⟩ := trialSortedPermutations_block hπ' h
      exact Finset.mem_map.mpr ⟨(ρ,τ), Finset.mem_univ _, rfl⟩
    · intro h
      obtain ⟨⟨ρ,τ⟩, _, rfl⟩ := Finset.mem_map.mp h
      exact trialBlockPerm_sorted hπ' ρ τ
  rw [he, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm]
  simp

/-- Place a product amplitude on the single labelled active-first
pattern before applying full Bose symmetrization. -/
def trialAnnularLabelled {p q : ℕ} (V : Set Space3)
    (g : (Shell p × Shell q) → (Spins p × Spins q) → ℂ) : Sector (p+q) :=
  (trialActivePattern V (trialAnnularPattern p q)).indicator fun k i =>
    g ((trialAnnularAppend p q).symm k) ((trialAnnularSpinAppend p q).symm i)

/-- The normalized product extension is the full Fock symmetrizer
of the labelled row with exactly one binomial square-root factor. -/
theorem trialAnnularExtend_eq_symmetrize {p q : ℕ} (V : Set Space3)
    (g : (Shell p × Shell q) → (Spins p × Spins q) → ℂ) :
    trialAnnularExtend V g =
      (Real.sqrt ((p+q).choose p : ℝ) : ℂ) • symmetrize (trialAnnularLabelled V g) := by
  ext k i
  let S := trialSortedPermutations V k
  let f (σ : Equiv.Perm (Fin (p+q))) :=
    g ((trialAnnularAppend p q).symm (k ∘ σ)) ((trialAnnularSpinAppend p q).symm (i ∘ σ))
  have he : (∑ σ : Equiv.Perm (Fin (p+q)), trialAnnularLabelled V g (k ∘ σ) (i ∘ σ)) =
      ∑ σ ∈ S, f σ := by
    change _ = ∑ σ ∈ (Finset.univ.filter (fun π : Equiv.Perm (Fin (p+q)) =>
      k ∘ π ∈ trialActivePattern V (trialAnnularPattern p q))), f σ
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases h : k ∘ σ ∈ trialActivePattern V (trialAnnularPattern p q)
    · simp only [trialAnnularLabelled, indicator_of_mem h, ite_eq_left h, f]
    · simp only [trialAnnularLabelled, indicator_of_notMem h, ite_eq_right h, Pi.zero_apply]
  let r : ℝ := Real.sqrt ((p+q).choose p : ℝ)
  change (∑ σ ∈ S, f σ) / ((S.card : ℂ) * (r : ℂ)) =
    (r : ℂ) * ((∑ σ : Equiv.Perm (Fin (p+q)), trialAnnularLabelled V g (k ∘ σ) (i ∘ σ)) /
      ((p+q).factorial : ℂ))
  rw [he]
  by_cases h : S.Nonempty
  · have hs := trialSortedPermutations_card h
    have hr : r ^ 2 = ((p+q).choose p : ℝ) := Real.sq_sqrt (by positivity)
    have hc : (S.card : ℂ) * (r : ℂ)^2 = ((p+q).factorial : ℂ) := by
      have hn := Nat.choose_mul_factorial_mul_factorial (show p ≤ p+q by omega)
      rw [show p+q-p = q by omega] at hn
      have hrr : (r : ℂ)^2 = ((p+q).choose p : ℂ) := by exact_mod_cast hr
      rw [hs, hrr]
      exact_mod_cast (show p.factorial * q.factorial * (p+q).choose p = (p+q).factorial by
        simpa only [mul_comm ((p+q).choose p), mul_assoc] using hn)
    have hr' : (r : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (n := p+q) (k := p) (by omega))).ne'
    have hn : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.card_pos.ne'
    rw [← hc]
    field_simp
  · simp only [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, zero_div, mul_zero]

end QG.Scalar.Scattering
