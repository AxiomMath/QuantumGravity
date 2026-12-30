import QG.Scalar.Scattering.SoftLimits.Packets.HardMarks
import QG.Scalar.Scattering.SoftLimits.Packets.HardScale
import QG.Scalar.Scattering.Collision.Angular.Adjoint

/-! Above degree four the full block on a sufficiently small hard patch is
exactly the normalized tree. The reference prescription vanishes there. -/

noncomputable section
open Filter
open scoped Topology ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel

variable {r s : ℕ}

theorem ordinaryWindow_perm (A : CollisionData) (c : Constants) (p : Shell r) (q : Shell s)
    (σ : Equiv.Perm (Fin r)) (τ : Equiv.Perm (Fin s)) :
    ordinaryWindow A c (p ∘ σ) (q ∘ τ) = ordinaryWindow A c p q := by
  let e := Equiv.sumCongr σ τ
  have hk : signedLegs (p ∘ σ) (q ∘ τ) = signedLegs p q ∘ e := by
    funext a
    cases a <;> rfl
  have hmass (B : Finset (PairIndex r s)) :
      squareMass (signedLegs (p ∘ σ) (q ∘ τ)) B =
        squareMass (signedLegs p q) (e.finsetCongr B) := by
    rw [hk]
    simp only [squareMass, Equiv.finsetCongr_apply, Finset.sum_map, Equiv.toEmbedding_apply,
      Function.comp_apply]
  have hmem (B : Finset (PairIndex r s)) :
      B ∈ internal (PairIndex r s) ↔ e.finsetCongr B ∈ internal (PairIndex r s) := by
    simp only [internal, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Equiv.finsetCongr_apply, Finset.card_map]
  unfold ordinaryWindow
  rw [total_perm]
  apply congrArg (A.zeta (c.vertex * invariantMass (total p) / A.R (r + s)) * ·)
  exact Finset.prod_equiv e.finsetCongr hmem (fun B _ => by rw [hmass])

theorem ordinaryBlock_perm (A : CollisionData) (c : Constants) (r s : ℕ) :
    PermutationKernel (ordinaryBlock (r := r) (s := s) A c) := by
  intro σ τ p q i j
  rw [ordinaryBlock, ordinaryBlock, ordinaryWindow_perm, treeEntry_permutation c r s σ τ]

private theorem hard_prescription_ordinary (A : CollisionData) (c : Constants) (hd : 5 ≤ r+s)
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p : Shell r, ∀ q : Shell s,
      (∃ σ : Equiv.Perm (Fin r), p ∘ σ ∈ P) → (∃ τ : Equiv.Perm (Fin s), q ∘ τ ∈ Q) →
      total p = total q → ∀ full i j, prescribedBlock A c full r s (a • p) (a • q) i j =
        if full then ordinaryBlock A c (a • p) (a • q) i j else 0 := by
  by_cases hf : r = 2 ∧ s = 3
  · obtain ⟨rfl, rfl⟩ := hf
    filter_upwards [marked_hard A c h] with a ha p q hp hq ht full i j
    cases full <;> simp [prescribedBlock, ha p q hp hq ht]
  by_cases hb : r = 3 ∧ s = 2
  · obtain ⟨rfl, rfl⟩ := hb
    filter_upwards [marked_hard A c (hard_swap h)] with a ha p q hp hq ht full i j
    cases full <;> simp [prescribedBlock, ha q p hq hp ht.symm]
  apply Eventually.of_forall
  intro a p q _ _ _ full i j
  have hblock : prescribedBlock A c full r s =
      if full then ordinaryBlock A c else (0 : KernelRS r s) := by
    unfold prescribedBlock
    split <;> first | rfl | omega
  rw [hblock]
  cases full <;> rfl

/-- The scale threshold is independent of both spin labels, both shell
permutations, and the choice of the full or reference law. -/
theorem prescribedBlock_hard (A : CollisionData) (c : Constants) (hd : 5 ≤ r+s)
    {P : Set (Shell r)} {Q : Set (Shell s)} (h : Hard P Q) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ p : Shell r, ∀ q : Shell s,
      (∃ σ : Equiv.Perm (Fin r), p ∘ σ ∈ (fun k => a • k) '' P) →
      (∃ τ : Equiv.Perm (Fin s), q ∘ τ ∈ (fun l => a • l) '' Q) →
      total p = total q → ∀ full i j, prescribedBlock A c full r s p q i j =
        if full then treeEntry c p q i j / Real.sqrt (s.factorial * r.factorial : ℝ) else 0 := by
  filter_upwards [hard_prescription_ordinary A c hd h, ordinary_hard A c h,
    self_mem_nhdsWithin] with a hblock ho ha p q hp hq ht full i j
  have ha' : 0 < a := ha
  let k := a⁻¹ • p
  let l := a⁻¹ • q
  have hk : a • k = p := smul_inv_smul₀ ha'.ne' p
  have hl : a • l = q := smul_inv_smul₀ ha'.ne' q
  have hkl : total k = total l := by
    simp only [k, l, total_smul _ (inv_pos.mpr ha').le, ht]
  obtain ⟨σ, p', hp', he⟩ := hp
  obtain ⟨τ, q', hq', hf⟩ := hq
  have hσ : k ∘ σ ∈ P := by
    change a⁻¹ • (p ∘ σ) ∈ P
    rwa [← he, inv_smul_smul₀ ha'.ne']
  have hτ : l ∘ τ ∈ Q := by
    change a⁻¹ • (q ∘ τ) ∈ Q
    rwa [← hf, inv_smul_smul₀ ha'.ne']
  have hw : ordinaryWindow A c p q = 1 := by
    have hh := ho _ hσ _ hτ (by rw [signedLegs_sum_eq, total_perm, total_perm, hkl, sub_self])
    change ordinaryWindow A c ((a • k) ∘ σ) ((a • l) ∘ τ) = 1 at hh
    rwa [ordinaryWindow_perm, hk, hl] at hh
  have hh := hblock k l ⟨σ, hσ⟩ ⟨τ, hτ⟩ hkl full i j
  simpa only [hk, hl, ordinaryBlock, hw, Complex.ofReal_one, one_mul] using hh

end QG.Scalar.Scattering
