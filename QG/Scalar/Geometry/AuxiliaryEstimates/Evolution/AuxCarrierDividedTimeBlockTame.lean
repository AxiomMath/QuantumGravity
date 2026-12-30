import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierDividedPhysicalTame
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierDividedTailReserve
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderRealityOperators

/-! Absorption and tail control for the actual compressed time block in the
shifted divided space, with the highest factors kept in L². -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private carrierRescaledNorm from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private carrierDividedRescaledNorm_add_le carrierDividedRescaledNorm_neg carrierDividedRescaledNorm_cut_lt_top from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierConfigurationPrices

set_option maxHeartbeats 1600000 in
/-- The shifted divided inverse and exact compression defect are controlled
by physical coefficient and gradient prices and ordinary rescaled L² prices.
In particular the defect only needs the lower divided norm of the removed
acceleration to go to zero. -/
theorem exists_carrierDividedRescaledNorm_timeBlock_tame {m : ℕ} (hm : 3 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ (Q : ℝ) (n : ℕ)
      (a : CylinderL1) (da : Axis → CylinderL1) {B H : ℝ}, 0 ≤ B → 0 ≤ H → ‖a‖ < 1 →
      C * (B + H * ε ^ (-3/2 : ℝ)) ≤ 1 / 2 →
      (∀ i, ⇑(da i) =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i a) →
      ((fun p => a (-p)) =ᵐ[phaseFrequencyMeasure] fun p => star (a p)) →
      (∀ i, ModeConjugateSymmetric (fun l k => da i (l,k))) →
      (∀ t x, ‖(evalMode 0 (fun l k => a (l,k)) t x).re‖ ≤ B) →
      (∀ i t x, ‖(evalMode 0 (fun l k => da i (l,k)) t x).re‖ ≤ B) →
      carrierRescaledNorm ε m (fun l k => a (l,k)) ≤ ENNReal.ofReal H →
      (∀ i, carrierRescaledNorm ε m (fun l k => da i (l,k)) ≤ ENNReal.ofReal H) →
      let P := cylinderCut n
      let W := carrierDividedRescaledNorm ε Q m
      let I := Ring.inverse (cylinderTimeBlock n a)
      (∀ f : CylinderL2, cylinderRealityReflection f = f → W (I (P f)) ≤ 2 * W (P f)) ∧
      (∀ (f : CylinderL2) {E Elow : ℝ}, cylinderRealityReflection f = f → 0 ≤ E → 0 ≤ Elow →
          W (f - P f) ≤ ENNReal.ofReal E →
          carrierDividedRescaledNorm ε Q 2 (f - P f) ≤ ENNReal.ofReal Elow →
          W (I (P (f + cylinderConvolution a f)) - P f) ≤
            ENNReal.ofReal (2 * C * (B * E + H * ε ^ (-3/2 : ℝ) * Elow))) := by
  obtain ⟨C,hC,hConv⟩ := exists_carrierDividedRescaledNorm_convolution_physical_tame_le hm
  refine ⟨C,hC,?_⟩
  intro ε hε hε₁ Q n a da B H hB hH ha hSmall hda har hdar hBa hBda hHa hHda P W I
  have haReal : ModeConjugateSymmetric (fun l k => a (l,k)) :=
    cylinder_ae_section har
  have hC' := hConv hε hε₁ Q a da
  have hInverse (f : CylinderL2) (hf : cylinderRealityReflection f = f) : W (I (P f)) ≤ 2 * W (P f) := by
    let u := I (P f)
    obtain ⟨hCut, hBlock⟩ := cylinderTimeBlock_inverse_projected n a ha f
    change P u = u at hCut
    have hu : u = P f + -(P (cylinderConvolution a u)) := by
      change cylinderTimeBlock n a u = P f at hBlock
      rw [cylinderTimeBlock_apply, hCut] at hBlock
      exact eq_add_neg_of_add_eq hBlock
    have hur : cylinderRealityReflection u = u := cylinderTimeBlock_inverse_real n a ha har f hf
    have hU : W u < ∞ := by
      rw [← hCut]
      exact carrierDividedRescaledNorm_cut_lt_top (by rwa [abs_of_pos hε]) Q m n u
    have hF : W (P f) < ∞ := carrierDividedRescaledNorm_cut_lt_top (by rwa [abs_of_pos hε]) Q m n f
    let E := (W u).toReal
    have hE : 0 ≤ E := ENNReal.toReal_nonneg
    have hEW : ENNReal.ofReal E = W u := ENNReal.ofReal_toReal hU.ne
    have hLow : carrierDividedRescaledNorm ε Q 2 u ≤ ENNReal.ofReal E :=
      (carrierDividedRescaledNorm_order_mono ε Q (by omega : 2 ≤ m) u).trans_eq hEW.symm
    have hProduct := hC' u hB hH hE hE hda haReal hdar ((cylinderRealityReflection_eq_iff _).mp hur)
      hBa hBda hHa hHda hEW.ge hLow
    have hProduct' : W (P (cylinderConvolution a u)) ≤ (1 / 2 : ℝ≥0∞) * W u := by
      refine (carrierDividedRescaledNorm_cut_le ε Q m n _).trans (hProduct.trans ?_)
      have he : C * (B * E + H * ε ^ (-3/2 : ℝ) * E) ≤ (1 / 2) * E := by
        rw [show C * (B * E + H * ε ^ (-3/2 : ℝ) * E) = (C * (B + H * ε ^ (-3/2 : ℝ))) * E by ring]
        exact mul_le_mul_of_nonneg_right hSmall hE
      refine (ENNReal.ofReal_le_ofReal he).trans_eq ?_
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), hEW,
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hAbs : W u ≤ W (P f) + (1 / 2 : ℝ≥0∞) * W u := by
      calc
        W u ≤ W (P f) + W (P (cylinderConvolution a u)) := by
          simpa only [carrierDividedRescaledNorm_neg] using
            (le_of_eq (congrArg W hu)).trans
              (carrierDividedRescaledNorm_add_le ε Q m (P f) (-(P (cylinderConvolution a u))))
        _ ≤ _ := add_le_add le_rfl hProduct'
    have hReal := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨hF.ne, ENNReal.mul_ne_top (by norm_num) hU.ne⟩) hAbs
    rw [ENNReal.toReal_add hF.ne (ENNReal.mul_ne_top (by norm_num) hU.ne), ENNReal.toReal_mul,
      ENNReal.toReal_div] at hReal
    norm_num at hReal
    have hResult : (W u).toReal ≤ 2 * (W (P f)).toReal := by linarith
    simpa only [u, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hU.ne, ENNReal.ofReal_toReal hF.ne] using
      ENNReal.ofReal_le_ofReal hResult
  refine ⟨hInverse,?_⟩
  intro f E Elow hf hE hElow hHi hLo
  change W (Ring.inverse (cylinderTimeBlock n a) (cylinderCut n (f + cylinderConvolution a f)) - cylinderCut n f) ≤ _
  rw [cylinderTimeBlock_inverse_undivided_sub_cut n a ha]
  let g := f - P f
  have hg : cylinderRealityReflection g = g := by
    simp [g, P, cylinderRealityReflection_cut, hf]
  have hag : cylinderRealityReflection (cylinderConvolution a g) = cylinderConvolution a g :=
    (cylinderRealityReflection_convolution a har g).trans (congrArg (cylinderConvolution a) hg)
  have hProd := hC' g hB hH hE hElow hda haReal hdar ((cylinderRealityReflection_eq_iff _).mp hg)
    hBa hBda hHa hHda hHi hLo
  calc
    _ ≤ 2 * W (P (cylinderConvolution a g)) := hInverse _ hag
    _ ≤ 2 * ENNReal.ofReal (C * (B * E + H * ε ^ (-3/2 : ℝ) * Elow)) :=
      mul_le_mul_right ((carrierDividedRescaledNorm_cut_le ε Q m n _).trans hProd) _
    _ = _ := by rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num)]; ring_nf

end QG.Scalar.Geometry.AuxiliaryPrice
