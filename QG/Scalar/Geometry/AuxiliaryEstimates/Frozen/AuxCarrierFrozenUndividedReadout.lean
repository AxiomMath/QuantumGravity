import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenEnergyCommutator
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierLowerTimeCoefficient
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes

/-! A physical derivative price for the developed coefficient, using
the actual reached derivative and the fixed weighted Fourier price. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private eLpNorm_frozen_rescaledEnvelopeJet_one_le from QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFrozenEnergyCommutator
open private eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierRescaledEnvelopeJet_eq_ordered from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledLeibniz
open private evalMode_add from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes

private theorem eLpNorm_envelope_one_le_frozen (ε : ℝ) {d : ℕ} (hd : d ≤ 44)
    (I : Fin d → Index) (B : CylinderL1) :
    eLpNorm (fun p : PhaseFrequency => cylinderEnvelopeDifferentiated ε (some ∘ I)
      (fun l ξ => B (l,ξ)) p.1 p.2) 1 phaseFrequencyMeasure ≤
      eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => B (l,ξ))) 1 phaseFrequencyMeasure := by
  have h := eLpNorm_frozen_rescaledEnvelopeJet_one_le ε (m := 22) (f := fun l ξ => B (l,ξ)) I Finset.univ (by simpa using hd)
    (fun l => (Lp.stronglyMeasurable B).measurable.comp (measurable_const.prodMk measurable_id))
  have he : carrierRescaledEnvelopeJet ε I Finset.univ (fun l ξ => B (l,ξ)) =
      cylinderEnvelopeDifferentiated ε (some ∘ I) (fun l ξ => B (l,ξ)) := by
    funext l ξ
    rfl
  rwa [he] at h

set_option maxHeartbeats 1500000 in
theorem norm_evalMode_frozen_developed_envelope_le (ε : ℝ) {d : ℕ} (hd : d ≤ 44)
    (I : Fin d → Index) (B B₀ : CylinderL1) {F U : ℝ}
    (hF : 0 ≤ F)
    (hF₀ : eLpNorm (cylinderRescaledMode ε 22 (fun l ξ => B₀ (l,ξ)))
      1 phaseFrequencyMeasure ≤ ENNReal.ofReal F)
    (hB : modeSourceNorm 0 1 (cylinderEnvelopeDifferentiated ε (some ∘ I) (fun l ξ => B (l,ξ))) < ∞)
    (θ : ℝ) (x : Space3)
    (hRead : ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (some ∘ I) (fun l ξ => B (l,ξ))) θ x).re‖ ≤ U) :
    ‖(evalMode 0 (cylinderEnvelopeDifferentiated ε (some ∘ I) (fun l ξ => (B-B₀) (l,ξ))) θ x).re‖ ≤
      U + ‖auxFourierNormalization‖*F := by
  let D (b : CylinderL1) := cylinderEnvelopeDifferentiated ε (some ∘ I) (fun l ξ => b (l,ξ))
  have hm (b : CylinderL1) (l : ℤ) : Measurable (D b l) :=
    cylinderEnvelopeDifferentiated_measurable ε (some ∘ I)
      (fun i => (Lp.stronglyMeasurable b).measurable.comp (measurable_const.prodMk measurable_id)) l
  have hOne : modeSourceNorm 0 1 (D B₀) ≤ ENNReal.ofReal F := by
    rw [← eLpNorm_cylinderMode_L1_eq _ (hm B₀)]
    exact (eLpNorm_envelope_one_le_frozen ε hd I B₀).trans hF₀
  have hneg : modeSourceNorm 0 1 (fun l ξ => (-1 : ℂ) * D B₀ l ξ) < ∞ := by
    rw [modeSourceNorm_const_mul]
    exact ENNReal.mul_lt_top enorm_lt_top (hOne.trans_lt ENNReal.ofReal_lt_top)
  have hae (l : ℤ) : D (B-B₀) l =ᵐ[volume] ((D B + fun l ξ => (-1 : ℂ) * D B₀ l ξ) l) := by
    filter_upwards [cylinder_ae_section (Lp.coeFn_sub B B₀) l] with ξ hξ
    change (B-B₀) (l,ξ) = B (l,ξ)-B₀ (l,ξ) at hξ
    change (∏ j, cylinderEnvelopeEnergySymbol ε ((some ∘ I) j) (l,ξ)) * (B-B₀) (l,ξ) =
      D B l ξ + (-1 : ℂ)*D B₀ l ξ
    rw [hξ]
    simp only [D,cylinderEnvelopeDifferentiated,neg_mul,one_mul,sub_eq_add_neg,mul_add,mul_neg]
  have hFrozen := (evalMode_enorm_le (s := 0) 0 θ x (fun l => (hm B₀ l).aestronglyMeasurable)).trans
    (mul_le_mul' le_rfl hOne)
  have hFreeze : ‖(evalMode 0 (D B₀) θ x).re‖ ≤ ‖auxFourierNormalization‖*F := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ‖auxFourierNormalization‖*F), ofReal_norm,
      ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm]
    simpa only [← ofReal_norm,Complex.norm_real] using hFrozen
  change ‖(evalMode 0 (D (B-B₀)) θ x).re‖ ≤ _
  let G : ModeDensity := fun l ξ => (-1 : ℂ)*D B₀ l ξ
  have hSum := evalMode_add (f := D B) (g := G) 0 θ x
    (fun l => (hm B l).aestronglyMeasurable)
    (fun l => (measurable_const.mul (hm B₀ l)).aestronglyMeasurable) hB hneg
  have hEq : evalMode 0 (D (B-B₀)) θ x = evalMode 0 (D B + G) θ x :=
    evalMode_congr_ae 0 θ x hae
  rw [hEq,hSum]
  dsimp only [G]
  rw [evalMode_const_mul]
  simp only [neg_mul,one_mul,Complex.add_re,Complex.neg_re]
  exact (norm_add_le _ _).trans (add_le_add hRead (by simpa only [norm_neg] using hFreeze))

end QG.Scalar.Geometry.AuxiliaryPrice
