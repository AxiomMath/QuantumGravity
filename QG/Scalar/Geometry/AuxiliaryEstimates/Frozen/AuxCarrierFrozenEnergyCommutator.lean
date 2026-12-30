import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierReachedHighShiftedJet
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierTopTimeJet
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierLowerTimeCommutator

/-! Young's inequality prices the commutator at the fixed entrance.
The retained time rate loses one envelope derivative, which pays the
one lifted derivative in each spatial rate row. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledEnvelopeJet_eq_ordered from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledLeibniz
open private eLpNorm_cylinderMode_L1_eq from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private cylinderCut_norm_apply from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderTimeBlock
open private cylinderCutDerivative_cut_input from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedMatrix

private local instance : SFinite phaseFrequencyMeasure := by
  unfold phaseFrequencyMeasure
  infer_instance

private local instance : phaseFrequencyMeasure.IsAddRightInvariant := by
  unfold phaseFrequencyMeasure
  infer_instance

private theorem eLpNorm_frozen_rescaledEnvelopeJet_one_le (ε : ℝ) {d m : ℕ}
    (I : Fin d → Index) (S : Finset (Fin d)) (hS : S.card ≤ 2*m) {f : ModeDensity}
    (hf : ∀ l, Measurable (f l)) :
    eLpNorm (fun p : PhaseFrequency => carrierRescaledEnvelopeJet ε I S f p.1 p.2)
      1 phaseFrequencyMeasure ≤ eLpNorm (cylinderRescaledMode ε m f) 1 phaseFrequencyMeasure := by
  have hM : Measurable (fun p : PhaseFrequency => carrierRescaledEnvelopeJet ε I S f p.1 p.2) :=
    measurable_from_prod_countable_right (carrierRescaledEnvelopeJet_measurable ε I S hf)
  apply eLpNorm_mono hM.aestronglyMeasurable
  intro p
  rw [carrierRescaledEnvelopeJet_eq_ordered]
  let A : ℝ := 1 + (p.1 : ℝ)^2 + ε^2 * ‖p.2‖^2
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [sq_nonneg (p.1 : ℝ),mul_nonneg (sq_nonneg ε) (sq_nonneg ‖p.2‖)]
  let J : Fin S.card → Option Index := fun j => some (I (S.equivFin.symm j))
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ ≤ A^S.card * ‖f p.1 p.2‖^2 := by
      change ‖(∏ j, cylinderEnvelopeEnergySymbol ε (J j) p) * f p.1 p.2‖^2 ≤ _
      rw [← sum_norm_sq_cylinderEnvelopeEnergyJet]
      exact Finset.single_le_sum (f := fun W : Fin S.card → Option Index =>
        ‖(∏ j, cylinderEnvelopeEnergySymbol ε (W j) p) * f p.1 p.2‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ J)
    _ ≤ A^(2*m) * ‖f p.1 p.2‖^2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hS) (sq_nonneg _)
    _ = _ := by
      change _ = ‖((A^m : ℝ) : ℂ) * f p.1 p.2‖^2
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hA) m),
        mul_pow,← pow_mul,Nat.mul_comm]

set_option maxHeartbeats 2300000 in
theorem enorm_cylinderRescaledCutJet_frozen_commutator_le (ε : ℝ) {d : ℕ} (hd : d ≤ 44)
    (I : Fin d → Index) (n : ℕ) (B : CylinderL1) (v : CylinderL2) {F E : ℝ≥0∞}
    (hF : F < ∞) (hB : eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => B (l,ξ))) 1 phaseFrequencyMeasure ≤ F)
    (hV : ∀ W : Fin 43 → Option Index, ‖cylinderRescaledCutJet ε W n v‖ₑ ≤ E) :
    let J := cylinderRescaledCutJet ε (some ∘ I) n
    ‖J (cylinderTimePerturbation n B v) - cylinderTimePerturbation n B (J v)‖ₑ ≤
      (2 : ℝ≥0∞)^d * (F*E) := by
  intro J
  let P := cylinderCut n
  let f : ModeDensity := fun l ξ => B (l,ξ)
  let g : ModeDensity := fun l ξ => P v (l,ξ)
  let C (S : Finset (Fin d)) := cylinderConvolutionRaw
    (fun p => carrierRescaledEnvelopeJet ε I S f p.1 p.2)
    (fun p => carrierRescaledEnvelopeJet ε I (Finset.univ \ S) g p.1 p.2)
  have hf (l : ℤ) : Measurable (f l) :=
    (Lp.stronglyMeasurable B).measurable.comp (measurable_const.prodMk measurable_id)
  have hg (l : ℤ) : Measurable (g l) :=
    (Lp.stronglyMeasurable (P v)).measurable.comp (measurable_const.prodMk measurable_id)
  have hF₁ (S : Finset (Fin d)) :
      eLpNorm (fun p : PhaseFrequency => carrierRescaledEnvelopeJet ε I S f p.1 p.2)
        1 phaseFrequencyMeasure ≤ F :=
    (eLpNorm_frozen_rescaledEnvelopeJet_one_le ε I S ((Finset.card_le_univ S).trans (by simpa using hd)) hf).trans hB
  have hB₁ (S : Finset (Fin d)) : modeSourceNorm 0 1 (carrierRescaledEnvelopeJet ε I S f) < ∞ := by
    rw [← eLpNorm_cylinderMode_L1_eq _ (carrierRescaledEnvelopeJet_measurable ε I S hf)]
    exact (hF₁ S).trans_lt hF
  have hG (S : Finset (Fin d)) :
      MemLp (fun p : PhaseFrequency => carrierRescaledEnvelopeJet ε I S g p.1 p.2) 2 phaseFrequencyMeasure := by
    rw [carrierRescaledEnvelopeJet_eq_ordered]
    exact (Lp.memLp (cylinderRescaledCutJet ε _ n (P v))).ae_eq
      (cylinderRescaledCutJet_ae_of_projected ε _ n (P v) (cylinderCut_idem n v))
  have hLower (S : Finset (Fin d)) (hS : S.card ≤ 43) :
      eLpNorm (fun p : PhaseFrequency => carrierRescaledEnvelopeJet ε I S g p.1 p.2)
        2 phaseFrequencyMeasure ≤ E := by
    rw [carrierRescaledEnvelopeJet_eq_ordered]
    let V : Fin S.card → Option Index := fun j => some (I (S.equivFin.symm j))
    have he := cylinderRescaledCutJet_ae_of_projected ε V n (P v) (cylinderCut_idem n v)
    change eLpNorm (fun p : PhaseFrequency => cylinderEnvelopeDifferentiated ε V g p.1 p.2)
      2 phaseFrequencyMeasure ≤ E
    rw [← eLpNorm_congr_ae he, ← Lp.enorm_def, cylinderRescaledCutJet_cut ε V n v]
    obtain ⟨W,hW⟩ := exists_cylinderRescaledCutJet_eq_of_le ε n hS V
    rw [hW v]
    refine le_trans ?_ (hV W)
    rw [← ofReal_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (cylinderCut_norm_apply n _)
  have hRaw := carrierRescaledEnvelopeJet_convolutionRaw_commutator_ae ε I hf hg hB₁ hG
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
  have hSingle (S : Finset (Fin d)) (hS : S ∈ (Finset.univ : Finset (Fin d)).powerset.erase ∅) :
      eLpNorm (C S) 2 phaseFrequencyMeasure ≤ F*E := by
    have hdS := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1)
    have hCard : (Finset.univ \ S).card ≤ 43 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      omega
    refine (cylinderConvolutionRaw_bound
      (measurable_from_prod_countable_right (carrierRescaledEnvelopeJet_measurable ε I S hf))
      (measurable_from_prod_countable_right (carrierRescaledEnvelopeJet_measurable ε I (Finset.univ \ S) hg))).trans
      (mul_le_mul' (hF₁ S) (hLower _ hCard))
  refine ((eLpNorm_sum_le (by norm_num)).trans (Finset.sum_le_sum hSingle)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul' _ le_rfl
  have hcards : ((Finset.univ : Finset (Fin d)).powerset.erase ∅).card ≤ 2^d := by simp
  exact_mod_cast hcards

/-- The fixed coefficient estimate for words with identity slots. -/
theorem enorm_cylinderRescaledCutJet_frozen_commutator_option_le (ε : ℝ) {d : ℕ} (hd : d ≤ 44)
    (I : Fin d → Option Index) (n : ℕ) (B : CylinderL1) (v : CylinderL2) {F E : ℝ≥0∞}
    (hF : F < ∞) (hB : eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => B (l,ξ))) 1 phaseFrequencyMeasure ≤ F)
    (hV : ∀ W : Fin 43 → Option Index, ‖cylinderRescaledCutJet ε W n v‖ₑ ≤ E) :
    let J := cylinderRescaledCutJet ε I n
    ‖J (cylinderTimePerturbation n B v) - cylinderTimePerturbation n B (J v)‖ₑ ≤
      (2 : ℝ≥0∞)^d * (F*E) := by
  intro J
  let S := Finset.univ.filter (fun i => (I i).isSome)
  let W (j : Fin S.card) := (I (S.equivFin.symm j)).getD 0
  have hS : S.card ≤ d := by simpa using Finset.card_le_univ S
  have hW : J = cylinderRescaledCutJet ε (some ∘ W) n := cylinderRescaledCutJet_eq_selected ε I n
  rw [hW]
  exact (enorm_cylinderRescaledCutJet_frozen_commutator_le ε (hS.trans hd) W n B v hF hB hV).trans
    (mul_le_mul' (pow_le_pow_right' (by norm_num) hS) le_rfl)

theorem norm_cylinderRescaledCutJet_frozen_commutator_option_le (ε : ℝ) {d : ℕ} (hd : d ≤ 44)
    (I : Fin d → Option Index) (n : ℕ) (B : CylinderL1) (v : CylinderL2) {F E : ℝ}
    (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hB : eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => B (l,ξ))) 1 phaseFrequencyMeasure ≤
      ENNReal.ofReal F)
    (hV : ∀ W : Fin 43 → Option Index, ‖cylinderRescaledCutJet ε W n v‖ ≤ E) :
    let J := cylinderRescaledCutJet ε I n
    ‖J (cylinderTimePerturbation n B v) - cylinderTimePerturbation n B (J v)‖ ≤ 2^d * F*E := by
  have h := enorm_cylinderRescaledCutJet_frozen_commutator_option_le ε hd I n B v
    ENNReal.ofReal_lt_top hB (fun W => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hV W))
  have hFin : (2 : ℝ≥0∞)^d * (ENNReal.ofReal F*ENNReal.ofReal E) < ∞ := by
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num))
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hp := ENNReal.toReal_mono hFin.ne h
  simpa only [toReal_enorm,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal hF,ENNReal.toReal_ofReal hE,mul_assoc] using hp

/-- The commutator splits linearly between the fixed and developed coefficients. -/
theorem cylinderRescaledCutJet_commutator_split (ε : ℝ) {d : ℕ}
    (I : Fin d → Option Index) (n : ℕ) (C C₀ : CylinderL1) (v : CylinderL2) :
    let J := cylinderRescaledCutJet ε I n
    let comm (B : CylinderL1) := J (cylinderTimePerturbation n B v) -
      cylinderTimePerturbation n B (J v)
    comm C = comm C₀ + comm (C-C₀) := by
  intro J comm
  dsimp only [comm]
  simp only [map_sub, sub_apply]
  abel

end QG.Scalar.Geometry.AuxiliaryPrice
