import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierAffineFrozenOneSidedConvolution
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleTimeBlock

/-! Inversion of the compressed time block with separate frozen
Fourier L¹ and developed Fourier L² coefficient prices. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private enorm_cylinderCutRootWeight_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierFixedScaleTimeBlock

set_option maxHeartbeats 1700000 in
/-- The same unweighted (1/4) cap on the sum of the two mass prices
allows absorption at every derivative order. -/
theorem exists_cylinderTimeBlock_inverse_affine_fixed_scale_bound (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε : ℝ) (n : ℕ) (a a₀ : CylinderL1),
    ‖a₀‖ + ‖a-a₀‖ ≤ 1/4 →
    ∀ (g : CylinderL2) {D H₀ HΔ L₁ L₂ : ℝ},
    0 ≤ D → 0 ≤ H₀ → 0 ≤ HΔ → 0 ≤ L₁ → 0 ≤ L₂ →
    let v := Ring.inverse (cylinderTimeBlock n a) (cylinderCut n g)
    eLpNorm (carrierRootMode ε d g) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal D →
    eLpNorm (carrierRootMode ε d a₀) 1 phaseFrequencyMeasure ≤ ENNReal.ofReal H₀ →
    eLpNorm (carrierRootMode ε d (⇑(a-a₀))) 2 phaseFrequencyMeasure ≤ ENNReal.ofReal HΔ →
    eLpNorm v 1 phaseFrequencyMeasure ≤ ENNReal.ofReal L₁ →
    eLpNorm v 2 phaseFrequencyMeasure ≤ ENNReal.ofReal L₂ →
    eLpNorm (carrierRootMode ε d v) 2 phaseFrequencyMeasure ≤
      ENNReal.ofReal (2 * (D + C * (H₀ * L₂ + HΔ * L₁))) := by
  obtain ⟨K₀,_,hK₀,hFrozen⟩ := exists_carrierRootMode_convolutionRaw_frozen_one_sided d
  obtain ⟨KΔ,_,hKΔ,hDeveloped⟩ := exists_carrierRootMode_convolutionRaw_one_sided d
  let K := max K₀ KΔ
  have hK : K < ∞ := max_lt hK₀ hKΔ
  refine ⟨K.toReal,ENNReal.toReal_nonneg,?_⟩
  intro ε n a a₀ hMass g D H₀ HΔ L₁ L₂ hD hH₀ hHΔ hL₁ hL₂ v hG hA₀ hAΔ hV₁ hV₂
  let b := a-a₀
  let W := cylinderCutRootWeight ε d n
  let J := cylinderCut n
  let f₀ := cylinderConvolution a₀ v
  let fΔ := cylinderConvolution b v
  have ha_eq : a₀ + b = a := by dsimp only [b]; abel
  have ha : ‖a‖ < 1 := calc
    ‖a‖ = ‖a₀+b‖ := congrArg norm ha_eq.symm
    _ ≤ ‖a₀‖ + ‖b‖ := norm_add_le _ _
    _ ≤ 1/4 := hMass
    _ < 1 := by norm_num
  have hV := cylinderTimeBlock_inverse_projected n a ha g
  have hJ : J v = v := hV.1
  have hConv : cylinderConvolution a v = f₀ + fΔ := by
    rw [← ha_eq,map_add]
    rfl
  have hEq : v + J (f₀+fΔ) = J g := by
    have hRow : cylinderTimeBlock n a v = J g := hV.2
    have hCutV : cylinderCut n v = v := hJ
    simpa only [cylinderTimeBlock_apply,hCutV,hConv] using hRow
  have hWcut (x : CylinderL2) : ‖W (J x)‖ₑ = ‖W x‖ₑ := by
    rw [enorm_cylinderCutRootWeight_eq_weight_cut, enorm_cylinderCutRootWeight_eq_weight_cut]
    rw [show J (J x) = J x from cylinderCut_idem n x]
  have hVhigh : eLpNorm (carrierRootMode ε d v) 2 phaseFrequencyMeasure = ENNReal.ofReal ‖W v‖ := by
    rw [ofReal_norm,enorm_cylinderCutRootWeight_eq_weight_cut,hJ]
  have hConvNorm (x : CylinderL1) :
      ‖W (cylinderConvolution x v)‖ₑ ≤
        eLpNorm (carrierRootMode ε d (cylinderConvolutionRaw x v)) 2 phaseFrequencyMeasure := by
    refine (enorm_cylinderCutRootWeight_le ε d n _).trans (le_of_eq ?_)
    apply eLpNorm_congr_ae
    filter_upwards [cylinderConvolution_ae x v] with p hp
    simp only [carrierRootMode,hp]
  have hLow (x : CylinderL1) : eLpNorm x 1 phaseFrequencyMeasure = ENNReal.ofReal ‖x‖ := by
    rw [ofReal_norm,Lp.enorm_def]
  have hScale (x : CylinderL1) {H L : ℝ} (hH : 0 ≤ H) (hL : 0 ≤ L) :
      2 * (ENNReal.ofReal ‖x‖ * ENNReal.ofReal ‖W v‖) + K * (ENNReal.ofReal H * ENNReal.ofReal L) =
        ENNReal.ofReal (‖x‖ * (2*‖W v‖) + K.toReal * (H*L)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (norm_nonneg x),
      ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hK.ne, ENNReal.ofReal_mul hH]
    ac_rfl
  have hWF₀ : ‖W f₀‖ ≤ ‖a₀‖ * (2*‖W v‖) + K.toReal * (H₀*L₂) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_norm, ← hScale a₀ hH₀ hL₂, ← hLow, ← hVhigh]
    refine (hConvNorm a₀).trans ((hFrozen ε (Lp.stronglyMeasurable a₀).measurable
      (Lp.stronglyMeasurable v).measurable).trans ?_)
    exact add_le_add le_rfl (mul_le_mul' (le_max_left ..) (mul_le_mul' hA₀ hV₂))
  have hWFΔ : ‖W fΔ‖ ≤ ‖b‖ * (2*‖W v‖) + K.toReal * (HΔ*L₁) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_norm, ← hScale b hHΔ hL₁, ← hLow, ← hVhigh]
    refine (hConvNorm b).trans ((hDeveloped ε (Lp.stronglyMeasurable b).measurable
      (Lp.stronglyMeasurable v).measurable).trans ?_)
    exact add_le_add le_rfl (mul_le_mul' (le_max_right ..) ((mul_le_mul' hV₁ hAΔ).trans_eq (mul_comm ..)))
  have hTri : ‖W v‖ ≤ ‖W (J g)‖ + (‖W (J f₀)‖ + ‖W (J fΔ)‖) := by
    have h := congrArg W (eq_sub_of_add_eq hEq)
    rw [map_sub,map_add,map_add] at h
    rw [h]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
  have hWG : ‖W (J g)‖ ≤ D := (ENNReal.ofReal_le_ofReal_iff hD).mp (by
    rw [ofReal_norm,hWcut]
    exact (enorm_cylinderCutRootWeight_le ε d n g).trans hG)
  have hCutNorm (x : CylinderL2) : ‖W (J x)‖ = ‖W x‖ := by
    apply (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [ofReal_norm] using hWcut x
  rw [hCutNorm f₀,hCutNorm fΔ] at hTri
  rw [hVhigh]
  apply ENNReal.ofReal_le_ofReal
  have hAbsorb := mul_le_mul_of_nonneg_right hMass (show 0 ≤ 2*‖W v‖ by positivity)
  change (‖a₀‖+‖b‖)*(2*‖W v‖) ≤ _ at hAbsorb
  rw [add_mul] at hAbsorb
  rw [mul_add]
  linarith only [hTri,hWG,hWF₀,hWFΔ,hAbsorb]

end QG.Scalar.Geometry.AuxiliaryPrice
