import QG.Scalar.Fields.Reconstruction.ProbeInfrared
import QG.Boson.Removal.Spin

/-! The three quadratic removal symbols at the canonical probe weight. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal
open private firstLeg_memLp_of_weighted firstLeg_support weighted_firstLeg integral_firstLeg
  from QG.Boson.Removal.Spin

/-- The contracted cubic uses precisely the natural one-leg infrared
weight in the three quadratic Fock symbols. -/
theorem probeRemoval_spin_pair_symbols (m : ℕ) (C : ℝ) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n : ℕ) (K : Shell 3 → ℂ), Measurable K →
      (∀ k i, ‖K k‖ ≤ C * shellMajorant n (k i)) →
      ∀ f : Amp, Amplitude f → Amplitude (weightAmp (removalWeight) f) →
      ∀ a b d : Component, ∃ (K20 : Modes 2 × Modes 0 → ℂ) (K11 : Modes 1 × Modes 1 → ℂ)
        (K02 : Modes 0 × Modes 2 → ℂ),
        (MemLp K20 2 ((dm 2).prod (dm 0)) ∧
          MemLp (costly m K20) 2 ((dm 2).prod (dm 0)) ∧
          (∫ p, ‖costly m K20 p‖ ^ 2 ∂(dm 2).prod (dm 0)) ≤
            D * normAmp (weightAmp (removalWeight) f) ^ 2) ∧
        (MemLp K11 2 ((dm 1).prod (dm 1)) ∧
          MemLp (costly m K11) 2 ((dm 1).prod (dm 1)) ∧
          (∫ p, ‖costly m K11 p‖ ^ 2 ∂(dm 1).prod (dm 1)) ≤
            D * normAmp (weightAmp (removalWeight) f) ^ 2) ∧
        (MemLp K02 2 ((dm 0).prod (dm 2)) ∧
          MemLp (costly m K02) 2 ((dm 0).prod (dm 2)) ∧
          (∫ p, ‖costly m K02 p‖ ^ 2 ∂(dm 0).prod (dm 2)) ≤
            D * normAmp (weightAmp (removalWeight) f) ^ 2) ∧
        ∀ u v : realFrameSpace,
          symbol K20 (configuration u) (configuration v) =
            ((∫ p, spinTriple a b d K (frameRep (shift f)) (frameRep u) (frameRep u) p).re : ℂ) ∧
          symbol K11 (configuration u) (configuration v) =
            ((∫ p, spinTriple a b d K (frameRep (shift f)) (frameRep u) (frameRep v) p).re : ℂ) ∧
          symbol K02 (configuration u) (configuration v) =
            ((∫ p, spinTriple a b d K (frameRep (shift f)) (frameRep v) (frameRep v) p).re : ℂ) := by
  obtain ⟨D, hD, hpair⟩ := weightedPair_probe_infrared_bound C hC
  let A : ℝ := (3 ^ (2 * m) : ℝ)^2
  refine ⟨A * D * 4, by dsimp [A]; positivity, fun n K hKm hK f hf hwf a b d => ?_⟩
  let g : Amp := frameRep (shift f)
  have hg : Amplitude g := (frameRep_real (shift f)).1
  obtain ⟨hwg, hnorm⟩ := weighted_shift_bound (removalWeight)
    (fun k => by simp only [removalWeight, norm_neg]) hf hwf
  have hw := hpair n K hKm hK g hg hwg a
  have hw' : MemLp (weightedPlane (firstLeg a K g)) 2 volume := by
    rw [weighted_firstLeg]
    exact hw.1
  have hbound : A * (∫ p, ‖weightedPlane (firstLeg a K g) p‖ ^ 2) ≤
      A * D * 4 * normAmp (weightAmp (removalWeight) f) ^ 2 := by
    have hA : 0 ≤ A := sq_nonneg _
    calc
      _ ≤ A * (D * normAmp (weightAmp (removalWeight) g) ^ 2) := by
        rw [weighted_firstLeg]
        exact mul_le_mul_of_nonneg_left hw.2 hA
      _ ≤ A * (D * (2 * normAmp (weightAmp (removalWeight) f)) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) hnorm 2) hD.le) hA
      _ = _ := by ring
  obtain ⟨K20, K11, K02, h20, h11, h02, heval⟩ := pair_symbols b d m (firstLeg a K g)
    (firstLeg_memLp_of_weighted a hKm hg hw') hw' (firstLeg_support hK g a)
  refine ⟨K20, K11, K02, ⟨h20.1, h20.2.1, h20.2.2.trans hbound⟩,
    ⟨h11.1, h11.2.1, h11.2.2.trans hbound⟩, ⟨h02.1, h02.2.1, h02.2.2.trans hbound⟩,
    fun u v => ?_⟩
  have h (u v : realFrameSpace) := integral_firstLeg a b d K g (frameRep u) (frameRep v)
  simpa only [h u u, h u v, h v v] using heval u v

end QG.Scalar.Fields
