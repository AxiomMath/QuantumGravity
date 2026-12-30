import QG.Scalar.Scattering.Shifts.HardShiftSectionAction

/-! Symmetrization on the region with a uniquely smallest last momentum. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Canonical.HardShift

private theorem softMarked_perm_cases (σ : Equiv.Perm (Fin 3)) (h : σ 2 = 2) :
    σ = Equiv.refl _ ∨ σ = Equiv.swap 0 1 := by
  have hardIndex : ∀ i : Fin 3, i ≠ 2 → i = 0 ∨ i = 1 := by decide
  have h02 : σ 0 ≠ 2 := h ▸ σ.injective.ne (show (0 : Fin 3) ≠ 2 by decide)
  have h12 : σ 1 ≠ 2 := h ▸ σ.injective.ne (show (1 : Fin 3) ≠ 2 by decide)
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  rcases hardIndex (σ 0) h02 with h0 | h0
  · have h1 := (hardIndex (σ 1) h12).resolve_left (fun h1 => h01 (h0.trans h1.symm))
    left
    apply Equiv.ext
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h
  · have h1 := (hardIndex (σ 1) h12).resolve_right (fun h1 => h01 (h0.trans h1.symm))
    right
    apply Equiv.ext
    intro i
    fin_cases i
    · change σ 0 = Equiv.swap 0 1 (0 : Fin 3)
      simpa only [Equiv.swap_apply_left] using h0
    · change σ 1 = Equiv.swap 0 1 (1 : Fin 3)
      simpa only [Equiv.swap_apply_right] using h1
    · rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
      exact h

/-- At the unique smallest last radius, only the identity and the exchange
of the two hard legs contribute to normalized symmetrization. -/
theorem softMarked_symmetrize (w : Sector 3)
    (hw : ∀ k j, w k j ≠ 0 → ∀ i : Fin 2, ‖k 2‖ < ‖k i.castSucc‖)
    (k : Shell 3) (hk : ∀ i : Fin 2, ‖k 2‖ < ‖k i.castSucc‖) (j : Spins 3) :
    symmetrize w k j = (w k j + w (k ∘ Equiv.swap 0 1) (j ∘ Equiv.swap 0 1)) / 6 := by
  let P : Finset (Equiv.Perm (Fin 3)) := {Equiv.refl _, Equiv.swap 0 1}
  have hZero (σ : Equiv.Perm (Fin 3)) (hσ : σ ∉ P) : w (k ∘ σ) (j ∘ σ) = 0 := by
    have hNot : σ 2 ≠ 2 := by
      intro h2
      exact hσ (by simpa [P] using softMarked_perm_cases σ h2)
    have hInv : σ.symm 2 ≠ 2 := by
      intro h
      exact hNot (by simpa only [Equiv.apply_symm_apply] using (congrArg σ h).symm)
    obtain ⟨i, hi⟩ := Fin.eq_castSucc_of_ne_last (n := 2) hInv
    obtain ⟨l, hl⟩ := Fin.eq_castSucc_of_ne_last (n := 2) hNot
    by_contra hW
    have hLt := hw (k ∘ σ) (j ∘ σ) hW i
    simp only [Function.comp_apply, hi, Equiv.apply_symm_apply] at hLt
    exact hLt.asymm (hl ▸ hk l)
  have hSum : (∑ σ ∈ P, w (k ∘ σ) (j ∘ σ)) =
      ∑ σ : Equiv.Perm (Fin 3), w (k ∘ σ) (j ∘ σ) :=
    Finset.sum_subset (Finset.subset_univ _) (fun σ _ hσ => hZero σ hσ)
  have hNe : Equiv.refl (Fin 3) ≠ Equiv.swap 0 1 := by
    intro h
    have h0 := Equiv.congr_fun h (0 : Fin 3)
    simp at h0
  have hMem : Equiv.refl (Fin 3) ∉ ({Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))) :=
    fun h => hNe (Finset.mem_singleton.mp h)
  unfold symmetrize
  rw [← hSum]
  simp only [P, Finset.sum_insert hMem, Finset.sum_singleton, Equiv.coe_refl, Function.comp_id]
  norm_num [Nat.factorial_succ]

/-- The free-time conjugation preserves the strict radius ordering of the
marked section, so its normalized symmetrization retains the two hard orders. -/
theorem hardShiftFreeMarked_symmetrize (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) (t : ℝ) (u : Sector 2) (k : Shell 3)
    (hk : ∀ i : Fin 2, ‖k 2‖ < ‖k i.castSucc‖) (j : Spins 3) :
    symmetrize (hardShiftFreeMarked c B c.mass t u) k j =
      (hardShiftFreeMarked c B c.mass t u k j +
        hardShiftFreeMarked c B c.mass t u (k ∘ Equiv.swap 0 1) (j ∘ Equiv.swap 0 1)) / 6 := by
  apply softMarked_symmetrize _ ?_ k hk j
  intro q s hq
  rw [hardShiftFreeMarked_eq_conjugate c hB hsmall] at hq
  let d := hardShiftData c hB hsmall
  let v := hardShiftFreeMultiply c t u
  have hMarked : Canonical.HardShift.marked d v q s ≠ 0 := by
    intro h
    apply hq
    change _ * Canonical.HardShift.marked d v q s = 0
    rw [h, mul_zero]
  exact (Canonical.HardShift.marked_support d v q s hMarked).1.2.2.2

end QG.Scalar.Scattering
