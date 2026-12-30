import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularExtension
import QG.Scalar.Scattering.Radial.OccupationRadialValid

/-! Exact inversion of the normalized annular product on physical waves. -/

noncomputable section
open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering
open ScalarModel
open private trialBlockPerm trialBlockPerm_append trialSortedPermutations from
  QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularExtension
open private trialActivePattern_perm exists_trialPattern_perm from
  QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCount

/-- Restriction to the named active-then-inactive arrangement with the
physical Bose normalization. Its measure is the restricted product. -/
def trialAnnularRestrict {p q : ℕ} (w : Sector (p+q))
    (z : Shell p × Shell q) (i : Spins p × Spins q) : ℂ :=
  (Real.sqrt ((p+q).choose p : ℝ) : ℂ) * w (Fin.append z.1 z.2) (Fin.append i.1 i.2)

theorem trialAnnularRestrict_perm {p q : ℕ} {w : Sector (p+q)}
    (hw : ∀ (σ : Equiv.Perm (Fin (p+q))) k i, w (k ∘ σ) (i ∘ σ) = w k i)
    (σ : Equiv.Perm (Fin p)) (τ : Equiv.Perm (Fin q))
    (z : Shell p × Shell q) (i : Spins p × Spins q) :
    trialAnnularRestrict w (z.1 ∘ σ, z.2 ∘ τ) (i.1 ∘ σ, i.2 ∘ τ) =
      trialAnnularRestrict w z i := by
  unfold trialAnnularRestrict
  simp only [← trialBlockPerm_append, hw]

/-- For a permutation-invariant representative, extending the
normalized restriction is exactly the projection to the active count. -/
theorem trialAnnularExtend_restrict {p q : ℕ} (V : Set Space3) {w : Sector (p+q)}
    (hw : ∀ (σ : Equiv.Perm (Fin (p+q))) k i, w (k ∘ σ) (i ∘ σ) = w k i)
    (k : Shell (p+q)) (i : Spins (p+q)) :
    trialAnnularExtend V (trialAnnularRestrict w) k i =
      if (trialActiveLegs V k).card = p then w k i else 0 := by
  split_ifs with hk
  · let S := trialSortedPermutations V k (p := p) (q := q)
    have hh : (trialAnnularPattern p q).card = (trialActiveLegs V k).card := by
      rw [hk]
      exact card_trialAnnularPattern p q
    obtain ⟨σ, hσ⟩ := exists_trialPattern_perm _ _ hh
    have hm : σ ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      apply (trialActivePattern_perm V _ σ k).2
      simp only [hσ, trialActivePattern, mem_ofPred_eq]
    have hS : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨σ, hm⟩).ne'
    have hroot : (Real.sqrt ((p+q).choose p : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast Nat.choose_pos (n := p+q) (k := p) (by omega))).ne'
    have hterm (π : Equiv.Perm (Fin (p+q))) :
        trialAnnularRestrict w ((trialAnnularAppend p q).symm (k ∘ π))
          (fun j => i (π (j.castAdd q)), fun j => i (π (j.natAdd p))) =
          (Real.sqrt ((p+q).choose p : ℝ) : ℂ) * w k i := by
      unfold trialAnnularRestrict
      rw [← trialAnnularAppend_apply, MeasurableEquiv.apply_symm_apply]
      have he : Fin.append (fun j : Fin p => i (π (j.castAdd q)))
          (fun j : Fin q => i (π (j.natAdd p))) = i ∘ π := by
        funext a
        refine Fin.addCases ?_ ?_ a
        · intro a
          rw [Fin.append_left]
          rfl
        · intro a
          rw [Fin.append_right]
          rfl
      rw [he, hw]
    change (∑ π ∈ S, _) / (_ * _) = w k i
    simp_rw [hterm, Finset.sum_const, nsmul_eq_mul]
    change (↑S.card * ((Real.sqrt ((p+q).choose p : ℝ) : ℂ) * w k i)) /
      ((S.card : ℂ) * (Real.sqrt ((p+q).choose p : ℝ) : ℂ)) = w k i
    field_simp
  · exact congrFun (trialAnnularExtend_zero V (trialAnnularRestrict w) hk) i

/-- Every physical sector admits a representative whose normalized
annular restrictions extend back to its count projections. -/
theorem exists_trialAnnularExtend_restrict {p q : ℕ} (V : Set Space3)
    {w : Sector (p+q)} (hw : SymmetricSector w) :
    ∃ v : Sector (p+q), w =ᵐ[volume] v ∧
      (∀ i, Measurable (v · i)) ∧
      (∀ (σ : Equiv.Perm (Fin (p+q))) k i, v (k ∘ σ) (i ∘ σ) = v k i) ∧
      trialAnnularExtend V (trialAnnularRestrict v) =ᵐ[volume]
        fun k => if (trialActiveLegs V k).card = p then w k else 0 := by
  obtain ⟨v, hvM, hvP, hv⟩ := exists_measurable_symmetric_representative hw
  refine ⟨v, hv, hvM, hvP, ?_⟩
  filter_upwards [hv] with k hvk
  funext i
  rw [trialAnnularExtend_restrict V hvP]
  split_ifs with h
  · exact congrFun hvk.symm i
  · rfl

end QG.Scalar.Scattering
