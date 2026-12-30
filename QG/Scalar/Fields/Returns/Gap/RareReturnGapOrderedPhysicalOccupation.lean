import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledRows

/-! Bounded Wick rows on the completed carrier. The coordinate adjoints
implement the symmetric projection against physical test vectors. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private occupationPermute symmetrizedSpinCoord symmetrizedSpinCoord_ae
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation

variable {H : Hilbert} (S : Sectors H)

private theorem physical_spin_permute {n : ℕ} (u : H.E) (σ : Equiv.Perm (Fin n)) (s : Spins n) :
    occupationPermute σ (spinCoord S n (s ∘ σ) u) = spinCoord S n s u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (spinCoord S n (s ∘ σ) u) (shell_perm_preserving σ),
    (shell_perm_preserving σ).quasiMeasurePreserving.ae_eq_comp (spinCoord_ae S u (s ∘ σ)),
    (S.valid n u).2.1 σ, spinCoord_ae S u s] with k h₀ h₁ h₂ h₃
  exact h₀.trans (h₁.trans ((h₂ s).trans h₃.symm))

private def physicalSpinPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Spins n) where
  toFun s := s ∘ σ
  invFun s := s ∘ σ.symm
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

/-- Against a symmetric test vector the symmetric projection of an
ordered shell wave has the same pairing as its ordered coordinates. -/
theorem rareReturn_ordered_physical_pairing {n : ℕ} (g : Spins n → SpinWave n) {v : H.E}
    (hv : S.wave n v =ᵐ[volume] symmetrize (fun k s => g s k))
    (hv₀ : ∀ m, m ≠ n → S.wave m v =ᵐ[volume] 0) (u : H.E) :
    ⟪u,v⟫_ℂ = ∑ s : Spins n, ⟪spinCoord S n s u, g s⟫_ℂ := by
  have he (s : Spins n) : spinCoord S n s v = symmetrizedSpinCoord g s := by
    apply Lp.ext
    have h : (fun k => S.wave n v k s) =ᵐ[volume]
        (fun k => symmetrize (fun q t => g t q) k s) :=
      hv.mono fun _ hk => congrFun hk s
    exact (spinCoord_ae S v s).trans (h.trans (symmetrizedSpinCoord_ae g s).symm)
  rw [sector_only_pairing S hv₀, sector_pairing]
  simp only [he, symmetrizedSpinCoord, inner_smul_right, inner_sum, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hσ (σ : Equiv.Perm (Fin n)) (s : Spins n) :
      ⟪spinCoord S n s u, occupationPermute σ (g (s ∘ σ))⟫_ℂ =
      ⟪spinCoord S n (s ∘ σ) u, g (s ∘ σ)⟫_ℂ := by
    rw [← physical_spin_permute S u σ s]
    exact (occupationPermute σ).inner_map_map _ _
  simp_rw [hσ]
  have hsum (σ : Equiv.Perm (Fin n)) :
      (∑ s : Spins n, ⟪spinCoord S n (s ∘ σ) u, g (s ∘ σ)⟫_ℂ) =
        ∑ s : Spins n, ⟪spinCoord S n s u, g s⟫_ℂ :=
    Equiv.sum_comp (physicalSpinPerm σ) (fun s => ⟪spinCoord S n s u, g s⟫_ℂ)
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  simp only [hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, ← mul_assoc, inv_mul_cancel₀ hfac,
    one_mul]

/-- The bounded map obtained by inserting ordered L² coordinates into
one occupation. On screened rows its wave is the full symmetric
projection and every other occupation vanishes. -/
def rareReturn_ordered_physicalLift {n : ℕ} (F : Spins n → H.E →L[ℂ] SpinWave n) : Op H :=
  ∑ s : Spins n, (spinCoord S n s).adjoint.comp (F s)

theorem rareReturn_ordered_physicalLift_wave {n : ℕ} (F : Spins n → H.E →L[ℂ] SpinWave n)
    (v : H.E) (hF : Ordered (fun k s => F s v k)) :
    (S.wave n (rareReturn_ordered_physicalLift S F v) =ᵐ[volume]
      symmetrize (fun k s => F s v k)) ∧
      ∀ m, m ≠ n → S.wave m (rareReturn_ordered_physicalLift S F v) =ᵐ[volume] 0 := by
  obtain ⟨y, hy, hy₀, _⟩ := rareReturn_liftOccupation S (fun s => F s v) hF
  have he : rareReturn_ordered_physicalLift S F v = y := by
    apply ext_inner_left ℂ
    intro u
    rw [rareReturn_ordered_physical_pairing S _ hy hy₀,
      rareReturn_ordered_physicalLift, sum_apply, inner_sum]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [he]
  exact ⟨hy, hy₀⟩

theorem rareReturn_ordered_physical_pure (n : ℕ) {u : H.E}
    (hu : ∀ m, m ≠ n → S.wave m u =ᵐ[volume] 0) :
    rareReturn_orderedOccupation S n u = u := by
  apply ext_inner_left ℂ
  intro v
  have hproj (m : ℕ) := (ShellObservable.number.spectral_event S
    {(n : ℝ)} (measurableSet_singleton _) m u)
  rw [← (S.inner v _).tsum_eq, ← (S.inner v u).tsum_eq]
  congr 1
  funext m
  apply sectorInner_congr (Filter.EventuallyEq.rfl)
  by_cases hm : m = n
  · subst m
    exact hproj n |>.mono fun _ hk => by simpa [ShellObservable.number, rareReturn_orderedOccupation] using hk
  · have hne : (m : ℝ) ≠ n := by exact_mod_cast hm
    have hzero : S.wave m (rareReturn_orderedOccupation S n u) =ᵐ[volume] 0 :=
      (hproj m).mono fun _ hk => by
        simpa [ShellObservable.number, rareReturn_orderedOccupation, hne] using hk
    exact hzero.trans (hu m hm).symm

end QG.Scalar.Fields
