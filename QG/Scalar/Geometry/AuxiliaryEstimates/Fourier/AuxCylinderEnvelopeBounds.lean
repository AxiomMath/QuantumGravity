import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderEnvelopeLeibniz

/-! Mixed Young bounds for differentiated cylinder products. The commutator
uses at most one fewer derivative on the differentiated rate. -/

noncomputable section
open MeasureTheory QG.ScalarModel
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

private theorem cylinderEnvelopeJet_sum_bound {m : ℕ} (I : Fin m → Index)
    {f g H : PhaseFrequency → ℂ} (hf : Measurable f) (hg : Measurable g)
    (U : Finset (Finset (Fin m))) (B : Finset (Fin m) → ℝ≥0∞)
    (hB : ∀ S ∈ U,
      (eLpNorm (cylinderEnvelopeJet I S f) 1 phaseFrequencyMeasure *
        eLpNorm (cylinderEnvelopeJet I (Finset.univ \ S) g) 2 phaseFrequencyMeasure ≤ B S) ∨
      (eLpNorm (cylinderEnvelopeJet I S f) 2 phaseFrequencyMeasure *
        eLpNorm (cylinderEnvelopeJet I (Finset.univ \ S) g) 1 phaseFrequencyMeasure ≤ B S))
    (heq : H =ᵐ[phaseFrequencyMeasure] fun p => ∑ S ∈ U,
      cylinderConvolutionRaw (cylinderEnvelopeJet I S f)
        (cylinderEnvelopeJet I (Finset.univ \ S) g) p) :
    eLpNorm H 2 phaseFrequencyMeasure ≤ ∑ S ∈ U, B S := by
  let T (S : Finset (Fin m)) := cylinderConvolutionRaw (cylinderEnvelopeJet I S f)
    (cylinderEnvelopeJet I (Finset.univ \ S) g)
  have hsum : H =ᵐ[phaseFrequencyMeasure] ∑ S ∈ U, T S := by
    refine heq.trans (Filter.Eventually.of_forall fun p => ?_)
    change (∑ S ∈ U, T S p) = (∑ S ∈ U, T S) p
    rw [Finset.sum_apply]
  rw [eLpNorm_congr_ae hsum]
  refine (eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun S hS => ?_)
  have hfS := cylinderEnvelopeJet_measurable I S hf
  have hgS := cylinderEnvelopeJet_measurable I (Finset.univ \ S) hg
  rcases hB S hS with h | h
  · exact (cylinderConvolutionRaw_bound hfS hgS).trans h
  · exact (cylinderConvolutionRaw_bound_right hfS hgS).trans h

/-- The full derivative of a convolution has an L² bound obtained by
summing Young prices. Each split may put either factor in L¹. -/
theorem eLpNorm_cylinderEnvelopeJet_convolution_le {m : ℕ} (I : Fin m → Index)
    {f g : PhaseFrequency → ℂ} (hf : Measurable f) (hg : Measurable g)
    (B : Finset (Fin m) → ℝ≥0∞)
    (hB : ∀ S : Finset (Fin m),
      (MemLp (cylinderEnvelopeJet I S f) 1 phaseFrequencyMeasure ∧
        MemLp (cylinderEnvelopeJet I (Finset.univ \ S) g) 2 phaseFrequencyMeasure ∧
        eLpNorm (cylinderEnvelopeJet I S f) 1 phaseFrequencyMeasure *
        eLpNorm (cylinderEnvelopeJet I (Finset.univ \ S) g) 2 phaseFrequencyMeasure ≤ B S) ∨
      (MemLp (cylinderEnvelopeJet I S f) 2 phaseFrequencyMeasure ∧
        MemLp (cylinderEnvelopeJet I (Finset.univ \ S) g) 1 phaseFrequencyMeasure ∧
        eLpNorm (cylinderEnvelopeJet I S f) 2 phaseFrequencyMeasure *
        eLpNorm (cylinderEnvelopeJet I (Finset.univ \ S) g) 1 phaseFrequencyMeasure ≤ B S)) :
    eLpNorm (cylinderEnvelopeJet I Finset.univ (cylinderConvolutionRaw f g)) 2 phaseFrequencyMeasure ≤
      ∑ S ∈ Finset.univ.powerset, B S := by
  apply cylinderEnvelopeJet_sum_bound I hf hg Finset.univ.powerset B
  · intro S _
    exact (hB S).imp (fun h => h.2.2) (fun h => h.2.2)
  · apply cylinderEnvelopeJet_convolution_of_mixed_prices I hf hg
    intro S
    exact (hB S).imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)

private theorem card_cylinderEnvelopeComplement {m : ℕ} (S : Finset (Fin m)) :
    (Finset.univ \ S).card = m - S.card := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]

private theorem card_cylinderEnvelopeComplement_lt {m : ℕ} {S : Finset (Fin m)} (hS : S ≠ ∅) :
    (Finset.univ \ S).card < m := by
  have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
  have hle : S.card ≤ m := by simpa using Finset.card_le_card (Finset.subset_univ S)
  rw [card_cylinderEnvelopeComplement]
  omega

private theorem card_cylinderEnvelopeNonemptyPowerset (m : ℕ) :
    ((Finset.univ : Finset (Fin m)).powerset.erase ∅).card = 2 ^ m - 1 := by
  rw [Finset.card_erase_of_mem (by simp), Finset.card_powerset, Finset.card_univ, Fintype.card_fin]

/-- When the coefficient has only weighted L¹ control, the commutator
still uses one fewer L² derivative on the rate. This covers a static
coefficient whose Fourier density can have a Newton tail. -/
theorem eLpNorm_cylinderEnvelopeJet_commutator_le_of_left_L1 {m : ℕ} (I : Fin m → Index)
    {f g : PhaseFrequency → ℂ} (hf : Measurable f) (hg : Measurable g)
    (F G : ℝ≥0∞) (hF : F < ∞) (hG : G < ∞)
    (hf₁ : ∀ S : Finset (Fin m),
      eLpNorm (cylinderEnvelopeJet I S f) 1 phaseFrequencyMeasure ≤ F)
    (hg₂ : ∀ S : Finset (Fin m), S.card < m →
      eLpNorm (cylinderEnvelopeJet I S g) 2 phaseFrequencyMeasure ≤ G)
    (hgTop : MemLp (cylinderEnvelopeJet I Finset.univ g) 2 phaseFrequencyMeasure) :
    eLpNorm (cylinderEnvelopeJet I Finset.univ (cylinderConvolutionRaw f g) -
      cylinderConvolutionRaw f (cylinderEnvelopeJet I Finset.univ g)) 2 phaseFrequencyMeasure ≤
      (↑(2 ^ m - 1 : ℕ) : ℝ≥0∞) * (F * G) := by
  let U := (Finset.univ : Finset (Fin m)).powerset.erase ∅
  have hfit (S : Finset (Fin m)) :
      MemLp (cylinderEnvelopeJet I (Finset.univ \ S) g) 2 phaseFrequencyMeasure := by
    by_cases hS : S = ∅
    · simpa only [hS, Finset.sdiff_empty] using hgTop
    · exact (hg₂ _ (card_cylinderEnvelopeComplement_lt hS)).trans_lt hG
  have hmain := cylinderEnvelopeJet_sum_bound I hf hg U (fun _ => F * G)
    (fun S hS => Or.inl (mul_le_mul' (hf₁ S)
      (hg₂ _ (card_cylinderEnvelopeComplement_lt (Finset.ne_of_mem_erase hS)))))
    (cylinderEnvelopeJet_convolution_commutator I hf hg
      (fun S => Or.inl ⟨(hf₁ S).trans_lt hF, hfit S⟩))
  simpa only [Finset.sum_const, nsmul_eq_mul, U, card_cylinderEnvelopeNonemptyPowerset] using hmain

/-- In the commutator remainder, at least one envelope derivative falls
on the coefficient. Here the L² price for the differentiated rate stops
at order (m - 1), and the L¹ prices stop at order (m / 2). The bound is on
the full cylinder and has no Fourier-cutoff constant. -/
theorem eLpNorm_cylinderEnvelopeJet_commutator_le {m : ℕ} (I : Fin m → Index)
    {f g : PhaseFrequency → ℂ} (hf : Measurable f) (hg : Measurable g)
    (F₁ F₂ G₁ G₂ : ℝ≥0∞) (hF₁ : F₁ < ∞) (hF₂ : F₂ < ∞)
    (hG₁ : G₁ < ∞) (hG₂ : G₂ < ∞)
    (hf₁ : ∀ S : Finset (Fin m), S.card ≤ m / 2 →
      eLpNorm (cylinderEnvelopeJet I S f) 1 phaseFrequencyMeasure ≤ F₁)
    (hf₂ : ∀ S : Finset (Fin m),
      eLpNorm (cylinderEnvelopeJet I S f) 2 phaseFrequencyMeasure ≤ F₂)
    (hg₁ : ∀ S : Finset (Fin m), S.card ≤ m / 2 →
      eLpNorm (cylinderEnvelopeJet I S g) 1 phaseFrequencyMeasure ≤ G₁)
    (hg₂ : ∀ S : Finset (Fin m), S.card < m →
      eLpNorm (cylinderEnvelopeJet I S g) 2 phaseFrequencyMeasure ≤ G₂)
    (hgTop : MemLp (cylinderEnvelopeJet I Finset.univ g) 2 phaseFrequencyMeasure) :
    eLpNorm (cylinderEnvelopeJet I Finset.univ (cylinderConvolutionRaw f g) -
      cylinderConvolutionRaw f (cylinderEnvelopeJet I Finset.univ g)) 2 phaseFrequencyMeasure ≤
      (↑(2 ^ m - 1 : ℕ) : ℝ≥0∞) * max (F₁ * G₂) (F₂ * G₁) := by
  classical
  have hsmall (S : Finset (Fin m)) (h : ¬ S.card ≤ m / 2) :
      (Finset.univ \ S).card ≤ m / 2 := by
    rw [card_cylinderEnvelopeComplement]
    omega
  have hfit : ∀ S : Finset (Fin m),
      (MemLp (cylinderEnvelopeJet I S f) 1 phaseFrequencyMeasure ∧
        MemLp (cylinderEnvelopeJet I (Finset.univ \ S) g) 2 phaseFrequencyMeasure) ∨
      (MemLp (cylinderEnvelopeJet I S f) 2 phaseFrequencyMeasure ∧
        MemLp (cylinderEnvelopeJet I (Finset.univ \ S) g) 1 phaseFrequencyMeasure) := by
    intro S
    by_cases hs : S.card ≤ m / 2
    · refine Or.inl ⟨(hf₁ S hs).trans_lt hF₁, ?_⟩
      by_cases he : S = ∅
      · simpa only [he, Finset.sdiff_empty] using hgTop
      · exact (hg₂ _ (card_cylinderEnvelopeComplement_lt he)).trans_lt hG₂
    · exact Or.inr ⟨(hf₂ S).trans_lt hF₂,
        (hg₁ _ (hsmall S hs)).trans_lt hG₁⟩
  let U := (Finset.univ : Finset (Fin m)).powerset.erase ∅
  let B := max (F₁ * G₂) (F₂ * G₁)
  have hmain := cylinderEnvelopeJet_sum_bound I hf hg U (fun _ => B) (by
    intro S hS
    by_cases hs : S.card ≤ m / 2
    · exact Or.inl ((mul_le_mul' (hf₁ S hs)
        (hg₂ _ (card_cylinderEnvelopeComplement_lt (Finset.ne_of_mem_erase hS)))).trans (le_max_left _ _))
    · exact Or.inr ((mul_le_mul' (hf₂ S) (hg₁ _ (hsmall S hs))).trans (le_max_right _ _)))
    (cylinderEnvelopeJet_convolution_commutator I hf hg hfit)
  simpa only [Finset.sum_const, nsmul_eq_mul, U, B, card_cylinderEnvelopeNonemptyPowerset] using hmain

end QG.Scalar.Geometry.AuxiliaryPrice
