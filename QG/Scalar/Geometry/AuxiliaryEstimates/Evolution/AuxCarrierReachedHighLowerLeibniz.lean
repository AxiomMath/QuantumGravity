import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierLowerTimeCommutator
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledProjectedCommutator
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderTimeBlock
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledLeibniz

/-! The lower time estimate can absorb its own commutator using the
rescaled Fourier L² prices. It requires no pointwise time-rate input. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Convolution

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private eLpNorm_cylinderMode_L1_eq from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledEnvelopeJet_eq_ordered from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledLeibniz

private theorem eLpNorm_carrierRescaledEnvelopeJet_two_le (ε : ℝ) {d m : ℕ}
    (I : Fin d → Index) (S : Finset (Fin d)) (hS : S.card ≤ 2*m) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) :
    eLpNorm (fun p : PhaseFrequency => carrierRescaledEnvelopeJet ε I S f p.1 p.2)
      2 phaseFrequencyMeasure ≤ eLpNorm (cylinderRescaledMode ε m f) 2 phaseFrequencyMeasure := by
  simp only [carrierRescaledEnvelopeJet_eq_ordered]
  exact eLpNorm_cylinderEnvelopeDifferentiated_le ε hS _ hf

private theorem eLpNorm_carrierRescaledEnvelopeJet_one_le (K : ℝ≥0∞)
    (hK : ∀ {ε : ℝ}, 0 < ε → ∀ {f : ModeDensity}, (∀ l, Measurable (f l)) →
      modeSourceNorm 0 1 f ≤ K * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) *
        eLpNorm (cylinderRescaledMode ε 2 f) 2 phaseFrequencyMeasure)
    {ε : ℝ} (hε : 0 < ε) {d m : ℕ} (I : Fin d → Index) (S : Finset (Fin d))
    (hS : 4 + S.card ≤ 2*m) {f : ModeDensity} (hf : ∀ l, Measurable (f l)) :
    eLpNorm (fun p : PhaseFrequency => carrierRescaledEnvelopeJet ε I S f p.1 p.2)
      1 phaseFrequencyMeasure ≤ K * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) *
        eLpNorm (cylinderRescaledMode ε m f) 2 phaseFrequencyMeasure := by
  rw [eLpNorm_cylinderMode_L1_eq _ (carrierRescaledEnvelopeJet_measurable ε I S hf),
    carrierRescaledEnvelopeJet_eq_ordered]
  exact (hK hε (cylinderEnvelopeDifferentiated_measurable ε _ hf)).trans
    (mul_le_mul' le_rfl (cylinderRescaledMode_derivative_le ε hS _ hf))

/-- In the order-43 time-block commutator, the leading split has
already been removed. Every remainder puts at most eight derivatives on
the time rate. A split with at most four derivatives on one factor uses
that factor in Fourier L¹ and the other in Fourier L². -/
theorem exists_eLpNorm_rescaledTimeCommutatorSplit_atFortyThree_le :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ {d : ℕ}, d ≤ 43 →
      ∀ (I : Fin d → Index) (S : Finset (Fin d)), S.Nonempty →
      ∀ {f g : ModeDensity}, (∀ l, Measurable (f l)) → (∀ l, Measurable (g l)) →
      eLpNorm (cylinderConvolutionRaw
        (fun p => carrierRescaledEnvelopeJet ε I S f p.1 p.2)
        (fun p => carrierRescaledEnvelopeJet ε I (Finset.univ \ S) g p.1 p.2)) 2 phaseFrequencyMeasure ≤
      K * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) *
        eLpNorm (cylinderRescaledMode ε 22 f) 2 phaseFrequencyMeasure *
        eLpNorm (cylinderRescaledMode ε 21 g) 2 phaseFrequencyMeasure := by
  obtain ⟨K,hK,hL⟩ := exists_cylinderRescaledL1_bound
  refine ⟨K,hK,?_⟩
  intro ε hε d hd I S hS f g hf hg
  let V := Finset.univ \ S
  have hcardS : S.card ≤ d := by simpa using Finset.card_le_univ S
  have hcardV : V.card = d - S.card := by
    simp only [V,Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin]
  have hpos := Finset.card_pos.mpr hS
  have hfm : Measurable (fun p : PhaseFrequency => carrierRescaledEnvelopeJet ε I S f p.1 p.2) := measurable_from_prod_countable_right (carrierRescaledEnvelopeJet_measurable ε I S hf)
  have hgm : Measurable (fun p : PhaseFrequency => carrierRescaledEnvelopeJet ε I V g p.1 p.2) := measurable_from_prod_countable_right (carrierRescaledEnvelopeJet_measurable ε I V hg)
  change eLpNorm (cylinderConvolutionRaw _ (fun p => carrierRescaledEnvelopeJet ε I V g p.1 p.2)) _ _ ≤ _
  by_cases hsmall : S.card ≤ 21
  · exact (cylinderConvolutionRaw_bound hfm hgm).trans (mul_le_mul'
      (eLpNorm_carrierRescaledEnvelopeJet_one_le K hL hε I S (m := 22) (by omega) hf)
      (eLpNorm_carrierRescaledEnvelopeJet_two_le ε I V (m := 21) (by omega) hg))
  · refine (cylinderConvolutionRaw_bound_right hfm hgm).trans ((mul_le_mul'
      (eLpNorm_carrierRescaledEnvelopeJet_two_le ε I S (m := 22) (by omega) hf)
      (eLpNorm_carrierRescaledEnvelopeJet_one_le K hL hε I V (m := 21) (by omega) hg)).trans_eq ?_)
    ac_rfl


theorem exists_enorm_cylinderRescaledCutJet_time_commutator_atFortyThree_le :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ {ε : ℝ}, 0 < ε → ∀ {d : ℕ}, d ≤ 43 →
      ∀ (I : Fin d → Index) (n : ℕ) (B : CylinderL1) (v : CylinderL2),
      (∀ S, modeSourceNorm 0 1 (carrierRescaledEnvelopeJet ε I S (fun l ξ => B (l,ξ))) < ∞) →
      let J := cylinderRescaledCutJet ε (some ∘ I) n
      let P := cylinderCut n
      ‖J (cylinderTimePerturbation n B v) - cylinderTimePerturbation n B (J v)‖ₑ ≤
      (2 : ℝ≥0∞)^d * (K * ENNReal.ofReal (ε ^ (-3/2 : ℝ)) *
        eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => B (l,ξ))) 2 phaseFrequencyMeasure *
        eLpNorm (cylinderRescaledMode ε 21 (fun l ξ => P v (l,ξ))) 2 phaseFrequencyMeasure) := by
  obtain ⟨K,hK,hSplit⟩ := exists_eLpNorm_rescaledTimeCommutatorSplit_atFortyThree_le
  refine ⟨K,hK,?_⟩
  intro ε hε d hd I n B v hB J P
  let f : ModeDensity := fun l ξ => B (l,ξ)
  let g : ModeDensity := fun l ξ => P v (l,ξ)
  let C (S : Finset (Fin d)) := cylinderConvolutionRaw
    (fun p => carrierRescaledEnvelopeJet ε I S f p.1 p.2)
    (fun p => carrierRescaledEnvelopeJet ε I (Finset.univ \ S) g p.1 p.2)
  have hf (l : ℤ) : Measurable (f l) :=
    (Lp.stronglyMeasurable B).measurable.comp (measurable_const.prodMk measurable_id)
  have hg (l : ℤ) : Measurable (g l) :=
    (Lp.stronglyMeasurable (P v)).measurable.comp (measurable_const.prodMk measurable_id)
  have hG (S : Finset (Fin d)) :
      MemLp (fun p : PhaseFrequency => carrierRescaledEnvelopeJet ε I S g p.1 p.2) 2 phaseFrequencyMeasure := by
    rw [carrierRescaledEnvelopeJet_eq_ordered]
    exact (Lp.memLp (cylinderRescaledCutJet ε _ n (P v))).ae_eq
      (cylinderRescaledCutJet_ae_of_projected ε _ n (P v) (cylinderCut_idem n v))
  have hRaw := carrierRescaledEnvelopeJet_convolutionRaw_commutator_ae ε I hf hg hB hG
  have hProj := cylinderRescaledCutJet_commutator_ae ε (some ∘ I) n B (P v) (cylinderCut_idem n v)
  have hEq : ⇑(J (cylinderTimePerturbation n B v) - cylinderTimePerturbation n B (J v) : CylinderL2)
      =ᵐ[phaseFrequencyMeasure] (cylinderCutSet n).indicator (∑ S ∈ Finset.univ.powerset.erase ∅, C S) := by
    change ⇑(J (P (cylinderConvolution B (P v))) - P (cylinderConvolution B (P (J v))) : CylinderL2) =ᵐ[_] _
    rw [← cylinderRescaledCutJet_cut ε (some ∘ I) n v]
    refine hProj.trans ?_
    filter_upwards [hRaw] with p hp
    by_cases hcut : p ∈ cylinderCutSet n
    · simp only [Set.indicator_of_mem hcut]
      simpa only [C, f, g, cylinderEnvelopeDifferentiated, Function.comp_apply, carrierRescaledEnvelopeJet,
        Pi.sub_apply, Finset.prod_empty, one_mul] using hp
    · simp only [Set.indicator_of_notMem hcut]
  rw [Lp.enorm_def,eLpNorm_congr_ae hEq]
  refine (eLpNorm_indicator_le _ (cylinderCutSet_measurable n).nullMeasurableSet).trans ?_
  refine ((eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum fun S hS =>
    hSplit hε hd I S (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1) hf hg)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul' _ le_rfl
  have hcards : ((Finset.univ : Finset (Fin d)).powerset.erase ∅).card ≤ 2^d := by simp
  exact_mod_cast hcards

end QG.Scalar.Geometry.AuxiliaryPrice
