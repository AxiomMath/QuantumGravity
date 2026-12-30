import QG.Scalar.Scattering.LateTime.Waves.LateManyWave
import QG.Scalar.Scattering.Clustering.FieldSplitCharge

/-! Free inversion of a regular many-group numerator. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel
open private inverse_free_signed_phase from QG.Scalar.Scattering.Clustering.FieldSplitCharge

/-- The actual inverse free flight preserves the occupation cutoff and the
size and Lipschitz bounds of the phase coefficients at every real date. -/
theorem LateManyWave.free {c : Constants} {x : Realized c} {N : ℕ}
    {t E D L : ℝ} {u : x.H.E} (h : LateManyWave x N t E D L u) :
    LatePhaseWave x N true t D L (x.F.free (-t) u) := by
  have hfree (n : ℕ) : ∀ᵐ k ∂volume,
      x.F.wave n (x.F.free (-t) u) k =
        forward c.hbar (-t) (freeTotal c.hbar k).1 • x.F.wave n u k :=
    fock_energy_bounded_wave x.F (Recognition.forwardBB c.hbar (-t)) n u
  refine ⟨(finiteCount_iff N _).mpr ?_, ?_⟩
  · intro n hn
    filter_upwards [hfree n, (finiteCount_iff N u).mp h.1 n hn] with k hfreek hzero
    change x.F.wave n u k = 0 at hzero
    rw [hfreek, hzero, smul_zero]
    rfl
  · intro n hn
    obtain ⟨f, hf, hsupport, hwave⟩ := h.2 n hn
    refine ⟨fun p => f p.val, ?_, ?_⟩
    · intro p i
      refine ⟨fun k => (hf p.val).size k i, ?_, fun k l => (hf p.val).lip k l i⟩
      intro k hk
      by_contra hne
      exact hk.not_ge ((hf p.val).support k i hne).1
    · filter_upwards [hfree n, hwave] with k hfreek hwavek
      rw [hfreek, hwavek]
      funext i
      simp only [signedPhaseSector, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        Finset.sum_apply, latePhaseTerm]
      let g (p : SignedPhasePartition n) := cis (t * splitGap c p k) * f p k i
      calc
        _ = ∑ p, g p := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← mul_assoc, inverse_free_signed_phase]
        _ = ∑ p ∈ Finset.univ.filter
            (fun p => IsSignedPhasePartition p ∧ (true = true → IsSplitPartition p)), g p := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp => ?_
          have hnot : ¬ FieldMany p := fun hm =>
            hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm.split.1, fun _ => hm.split⟩)
          simp only [g, hsupport p hnot, Pi.zero_apply, mul_zero]
        _ = ∑ p : LatePhaseIndex n true, g p.val :=
          Finset.sum_subtype _ Finset.mem_filter_univ g

end QG.Scalar.Scattering
