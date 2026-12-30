import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineFrozenAllOrderCommutator
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineFrozenOneSidedConvolution
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleEnergyRows

/-! Split coefficient products for the exact cutoff forcing and the
commutators in the principal rows. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRootNorm carrierRootNorm_congr carrierRootNorm_add_le
  exists_carrierRootNorm_convolution_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleProducts
open private carrierRootMode_two_mul from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleConvolution
open private enorm_cylinderRescaledCutJet_commutator_fixed_scale from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleEnergyRows

/-- The low prices are the actual unweighted prices of the two pieces. The
frozen high norm pairs with the low L² norm of the differentiated rate. -/
theorem exists_carrierRootNorm_affine_convolution_le (d : ℕ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (p p₀ : CylinderL1) (v : CylinderL2),
      let q := p-p₀
      carrierRootNorm d (cylinderConvolution p v) ≤
        2 * ((‖p₀‖ₑ + ‖q‖ₑ) * carrierRootNorm d v) +
        C * (eLpNorm (carrierRootMode 1 d p₀) 1 phaseFrequencyMeasure *
            eLpNorm v 2 phaseFrequencyMeasure +
          eLpNorm v 1 phaseFrequencyMeasure * carrierRootNorm d q) := by
  obtain ⟨C₀,_,hC₀,hFrozen⟩ := exists_carrierRootMode_convolutionRaw_frozen_one_sided d
  obtain ⟨CΔ,hCΔ,hDev⟩ := exists_carrierRootNorm_convolution_le d
  let C := max C₀ CΔ
  refine ⟨C,max_lt hC₀ hCΔ,?_⟩
  intro p p₀ v q
  have hEq : cylinderConvolution p v =
      cylinderConvolution p₀ v + cylinderConvolution q v := by
    have he : p = p₀+q := by dsimp only [q]; abel
    conv_lhs => rw [he,map_add]
    rfl
  have h₀ : carrierRootNorm d (cylinderConvolution p₀ v) ≤
      2 * (‖p₀‖ₑ * carrierRootNorm d v) +
      C * (eLpNorm (carrierRootMode 1 d p₀) 1 phaseFrequencyMeasure *
        eLpNorm v 2 phaseFrequencyMeasure) := by
    rw [carrierRootNorm_congr d (cylinderConvolution_ae p₀ v),Lp.enorm_def]
    exact (hFrozen 1 (Lp.stronglyMeasurable p₀).measurable
      (Lp.stronglyMeasurable v).measurable).trans
      (add_le_add le_rfl (mul_le_mul' (le_max_left ..) le_rfl))
  have hΔ := (hDev q v).trans (add_le_add le_rfl (mul_le_mul' (le_max_right C₀ CΔ) le_rfl))
  rw [hEq]
  refine ((carrierRootNorm_add_le d _ _).trans (add_le_add h₀ hΔ)).trans_eq ?_
  ring

set_option maxHeartbeats 1700000 in
/-- The high commutator uses one fewer derivative of the cutoff rate.
The frozen part is measured in weighted L¹ and the developed part in
weighted L². Higher developed regularity only justifies the identity. -/
theorem enorm_cylinderRescaledCutJet_affine_commutator (m n : ℕ)
    (I : Fin (2*m) → Option Index) (p p₀ : CylinderL1) (v : CylinderL2)
    (hv : cylinderCut n v = v)
    (hF : eLpNorm (carrierRootMode 1 (2*m) p₀) 1 phaseFrequencyMeasure < ∞)
    (hReg : eLpNorm (cylinderWeightedMode (2*m+6) (fun l ξ => (p-p₀) (l,ξ)))
      2 phaseFrequencyMeasure < ∞) :
    let J := cylinderRescaledCutJet 1 I n
    let q := p-p₀
    ‖J (cylinderCut n (cylinderConvolution p v)) -
      cylinderCut n (cylinderConvolution p (J v))‖ₑ ≤
      (2 : ℝ≥0∞)^(2*m) *
        ((eLpNorm (carrierRootMode 1 (2*m) p₀) 1 phaseFrequencyMeasure +
          eLpNorm (carrierRootMode 1 1 q) 1 phaseFrequencyMeasure) *
            carrierRootNorm (2*m-1) v +
          eLpNorm v 1 phaseFrequencyMeasure * carrierRootNorm (2*m) q) := by
  intro J q
  let R (b : CylinderL1) :=
    J (cylinderCut n (cylinderConvolution b v)) - cylinderCut n (cylinderConvolution b (J v))
  have hR : R p = R p₀ + R q := by
    have he : p = p₀+q := by dsimp only [q]; abel
    conv_lhs => rw [he]
    simp only [R,map_add,add_apply]
    abel
  have hCutJ : cylinderCut n (J v) = J v := by
    rw [← cylinderRescaledCutJet_cut,hv]
  have hFrozen := enorm_cylinderRescaledCutJet_frozen_allOrder_commutator_option_le
    (d := 2*m) (m := m) (k := 2*m-1) 1 le_rfl (by omega) I n p₀ v hF
    (by rw [carrierRootMode_two_mul]) (fun W => enorm_cylinderRescaledCutJet_le_rootMode 1 W n v)
  change ‖J (cylinderCut n (cylinderConvolution p₀ (cylinderCut n v))) -
    cylinderCut n (cylinderConvolution p₀ (cylinderCut n (J v)))‖ₑ ≤ _ at hFrozen
  rw [hv,hCutJ] at hFrozen
  have hDev := enorm_cylinderRescaledCutJet_commutator_fixed_scale m n I q v hv hReg
  change ‖R p‖ₑ ≤ _
  rw [hR]
  exact (enorm_add_le _ _).trans ((add_le_add hFrozen hDev).trans_eq (by unfold carrierRootNorm; ring))

end QG.Scalar.Geometry.AuxiliaryPrice
