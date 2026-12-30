import QG.Scalar.Scattering.Products.FieldPhase

/-! Relabeling the positive blocks and taking the Bose permutation average. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel

variable {n g : ℕ} {p : SignedPhasePartition n}

/-- Renaming the legs preserves the positive partition and its block count. -/
theorem FieldBlocks.relabel (hp : FieldBlocks g p) (σ : Equiv.Perm (Fin n)) :
    FieldBlocks g (signedPhaseRelabel σ p) := by
  classical
  let e : (Finset (Fin n) × Bool) ≃ (Finset (Fin n) × Bool) :=
    (σ.symm.finsetCongr).prodCongr (Equiv.refl Bool)
  have hMem (a : Finset (Fin n) × Bool) :
      a ∈ signedPhaseRelabel σ p ↔ e.symm a ∈ p := Finset.mem_map_equiv
  have hLeg (a : Finset (Fin n) × Bool) (i : Fin n) :
      i ∈ a.1 ↔ σ i ∈ (e.symm a).1 := by
    change i ∈ a.1 ↔ σ i ∈ σ.finsetCongr a.1
    rw [Equiv.finsetCongr_apply, Finset.mem_map_equiv, Equiv.symm_apply_apply]
  have hSign (a : Finset (Fin n) × Bool) (ha : a ∈ signedPhaseRelabel σ p) : a.2 = false :=
    hp.2.1 (e.symm a) ((hMem a).mp ha)
  refine ⟨⟨?_, ?_, ?_⟩, hSign, ?_⟩
  · intro a ha
    obtain ⟨i, hi⟩ := hp.1.1 (e.symm a) ((hMem a).mp ha)
    exact ⟨σ.symm i, (hLeg a _).mpr (by simpa only [Equiv.apply_symm_apply] using hi)⟩
  · intro i
    obtain ⟨a, ha, hUnique⟩ := hp.1.2.1 (σ i)
    refine ⟨e a, ⟨(hMem _).mpr (by simpa only [Equiv.symm_apply_apply] using ha.1),
      (hLeg _ i).mpr (by simpa only [Equiv.symm_apply_apply] using ha.2)⟩, ?_⟩
    intro b hb
    calc
      b = e (e.symm b) := (e.apply_symm_apply b).symm
      _ = e a := congrArg e (hUnique (e.symm b) ⟨(hMem b).mp hb.1, (hLeg b i).mp hb.2⟩)
  · have hEmpty : (signedPhaseRelabel σ p).filter (fun a => a.2) = ∅ :=
      Finset.filter_false_of_mem fun a ha => by simp [hSign a ha]
    rw [hEmpty, Finset.card_empty]
    exact Nat.zero_le _
  · exact (Finset.card_map _).trans hp.2.2

private theorem signedPhaseRelabel_inverse (σ : Equiv.Perm (Fin n)) (p : SignedPhasePartition n) :
    signedPhaseRelabel σ.symm (signedPhaseRelabel σ p) = p :=
  (signedPhaseRelabel σ).symm_apply_apply p

/-- The Bose average preserves support invariant under relabeling. -/
theorem FieldPhaseOn.symmetrize {c : Constants} {P : SignedPhasePartition n → Prop}
    {u : ℝ → Sector n} (hu : FieldPhaseOn c P u)
    (hRelabel : ∀ p σ, P p → P (signedPhaseRelabel σ p)) :
    FieldPhaseOn c P (fun t => ScalarModel.symmetrize (u t)) := by
  classical
  obtain ⟨f, hf, hZero, hWave⟩ := hu
  let F (p : SignedPhasePartition n) (k : Shell n) (i : Spins n) :=
    (∑ σ : Equiv.Perm (Fin n), f (signedPhaseRelabel σ p) (k ∘ σ) (i ∘ σ)) / n.factorial
  refine ⟨F, ?_, ?_, ?_⟩
  · intro p i
    have hSum : MemLp (fun k : Shell n => ∑ σ : Equiv.Perm (Fin n),
        f (signedPhaseRelabel σ p) (k ∘ σ) (i ∘ σ)) 2 volume :=
      memLp_finsetSum Finset.univ fun σ _ =>
        (hf (signedPhaseRelabel σ p) (i ∘ σ)).comp_measurePreserving (Boson.shell_perm_preserving σ)
    simpa only [F, div_eq_mul_inv] using hSum.mul_const (n.factorial : ℂ)⁻¹
  · intro p hp
    have hOff (σ : Equiv.Perm (Fin n)) : ¬ P (signedPhaseRelabel σ p) := by
      intro h
      exact hp (signedPhaseRelabel_inverse σ p ▸ hRelabel _ σ.symm h)
    funext k i
    simp only [F, hZero _ (hOff _), Pi.zero_apply, Finset.sum_const_zero, zero_div]
  · intro t
    have hPerm : ∀ᵐ k : Shell n ∂volume,
        ∀ σ : Equiv.Perm (Fin n), u t (k ∘ σ) = signedPhaseSector c t f (k ∘ σ) :=
      ae_all_iff.mpr fun σ => (Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae (hWave t)
    filter_upwards [hPerm] with k hk
    funext i
    have hEntry (σ : Equiv.Perm (Fin n)) :
        signedPhaseSector c t f (k ∘ σ) (i ∘ σ) =
          ∑ p, signedPhaseFactor c p t k * f (signedPhaseRelabel σ p) (k ∘ σ) (i ∘ σ) := by
      unfold signedPhaseSector
      rw [← (signedPhaseRelabel σ).sum_comp]
      exact Finset.sum_congr rfl fun p _ => by rw [signedPhaseFactor_relabel]
    simp only [ScalarModel.symmetrize, hk, hEntry]
    simp only [signedPhaseSector, F, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
    rw [Finset.sum_comm]

/-- The Bose average retains the number of positive blocks. -/
theorem FieldPhase.symmetrize {c : Constants} {u : ℝ → Sector n} (hu : FieldPhase c g u) :
    FieldPhase c g (fun t => ScalarModel.symmetrize (u t)) :=
  FieldPhaseOn.symmetrize hu fun _ σ hp => hp.relabel σ

end QG.Scalar.Scattering
