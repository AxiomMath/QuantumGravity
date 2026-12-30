import QG.Scalar.Fields.Returns.Gap.RareReturnGapOrderedInstalledSpectral

/-! Energy prices for physical occupation waves given as the symmetric
projection of ordered Lebesgue coordinates. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral
open private symmetrizedSpinCoord symmetrizedSpinCoord_ae symmetrizedSpinCoord_norm
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapOccupation

/-- Pass a common momentum support and a component norm bound through
the actual symmetric projection, then to the maximal energy graph. -/
theorem rareReturn_ordered_occupation_price {H : Hilbert} (S : Sectors H) (c : Constants)
    {L R p M : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hp : 0 ≤ p)
    {n : ℕ} (g : Spins n → SpinWave n) {v : H.E}
    (hv : S.wave n v =ᵐ[volume] symmetrize (fun k s => g s k))
    (hv₀ : ∀ m, m ≠ n → S.wave m v =ᵐ[volume] 0)
    (hg : ∀ s, ‖g s‖ ≤ M)
    (hs : ∀ s, ∀ᵐ k ∂volume, g s k ≠ 0 → (∑ j, ‖k j‖) ≤ R/L) :
    (S.fock (L*c.hbar)).energy.graphBound p v
      ((1+c.hbar*R)^p * (Real.sqrt (Fintype.card (Spins n)) * M)) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hg (fun _ => sc))
  have he (s : Spins n) : spinCoord S n s v = symmetrizedSpinCoord g s := by
    apply Lp.ext
    have h : (fun k => S.wave n v k s) =ᵐ[volume]
        (fun k => symmetrize (fun q a => g a q) k s) :=
      hv.mono fun _ hk => congrFun hk s
    exact (spinCoord_ae S v s).trans (h.trans (symmetrizedSpinCoord_ae g s).symm)
  have hNorm : ‖v‖ ≤ Real.sqrt (Fintype.card (Spins n)) * M := by
    have hi := sector_only_pairing S hv₀ v
    rw [sector_pairing] at hi
    have h := congrArg Complex.re hi
    have hn : ‖v‖^2 = ∑ s : Spins n, ‖symmetrizedSpinCoord g s‖^2 := by
      simpa only [Complex.re_sum, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
        ← Complex.ofReal_pow, Complex.ofReal_re, he] using h
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hn, mul_pow, Real.sq_sqrt (by positivity)]
    exact (Finset.sum_le_sum fun s _ =>
      pow_le_pow_left₀ (norm_nonneg _) (symmetrizedSpinCoord_norm g hg s) 2).trans_eq (by simp)
  have hSupp : ∀ m, ∀ᵐ k ∂volume, S.wave m v k ≠ 0 →
      (freeTotal (L*c.hbar) k).1 ≤ c.hbar*R := by
    intro m
    by_cases hm : m = n
    · subst m
      have hPerm (σ : Equiv.Perm (Fin n)) (s : Spins n) :=
        (shell_perm_preserving σ).quasiMeasurePreserving.ae (hs (s ∘ σ))
      have hAll := ae_all_iff.mpr (fun σ => ae_all_iff.mpr (hPerm σ))
      filter_upwards [hv, hAll] with k hk hall hnon
      have hsum : (∑ j, ‖k j‖) ≤ R/L := by
        by_contra! hsum
        apply hnon
        rw [hk]
        funext s
        have hz (σ : Equiv.Perm (Fin n)) : g (s ∘ σ) (k ∘ σ) = 0 := by
          by_contra hne
          have h := hall σ s hne
          exact hsum.not_ge ((Equiv.sum_comp σ (fun j => ‖k j‖)) ▸ h)
        simp [symmetrize, hz]
      rw [freeTotal_time, ← Finset.mul_sum]
      have h := (le_div_iff₀ hL).mp hsum
      nlinarith only [mul_le_mul_of_nonneg_right h c.quantum.le]
    · exact (hv₀ m hm).mono fun _ hk h => (h hk).elim
  obtain ⟨w, hw, hn⟩ := rareReturn_ordered_sectorEnergy_price S
    (mul_nonneg hL.le c.quantum.le) (mul_nonneg c.quantum.le hR) hp hSupp
  exact ⟨w, hw, hn.trans (mul_le_mul_of_nonneg_left hNorm (by positivity [c.quantum]))⟩

/-- A finite sum of ordered coordinates lives at the same momentum
radius. Its graph price is the sum of the component norm estimates. -/
theorem rareReturn_ordered_occupationSum_price {H : Hilbert} (S : Sectors H) (c : Constants)
    {ι : Type*} [Countable ι] (I : Finset ι) {L R p : ℝ}
    (hL : 0 < L) (hR : 0 ≤ R) (hp : 0 ≤ p)
    {n : ℕ} (g : ι → Spins n → SpinWave n) (M : ι → ℝ) {v : H.E}
    (hv : S.wave n v =ᵐ[volume] symmetrize (fun k s => (∑ i ∈ I, g i s) k))
    (hv₀ : ∀ m, m ≠ n → S.wave m v =ᵐ[volume] 0)
    (hg : ∀ i ∈ I, ∀ s, ‖g i s‖ ≤ M i)
    (hs : ∀ i ∈ I, ∀ s, ∀ᵐ k ∂volume, g i s k ≠ 0 → (∑ j, ‖k j‖) ≤ R/L) :
    (S.fock (L*c.hbar)).energy.graphBound p v
      ((1+c.hbar*R)^p * (Real.sqrt (Fintype.card (Spins n)) * ∑ i ∈ I, M i)) := by
  apply rareReturn_ordered_occupation_price S c hL hR hp _ hv hv₀
  · intro s
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => hg i hi s)
  · intro s
    have hAll := ae_all_iff.mpr (fun i => ae_all_iff.mpr fun hi => hs i hi s)
    filter_upwards [Lp.coeFn_finsetSum I (fun i => g i s), hAll] with k hk hall hn
    by_contra hh
    apply hn
    rw [hk, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i hi => by by_contra h; exact hh (hall i hi h)

end QG.Scalar.Fields
