import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierProductLimit
import QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierAccelerationPrice
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality

/-! The actual cylindrical convolution operator inherits the physical
tame norm bound for an analytic Fourier multiplier and a reached rate. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal Topology Convolution

namespace QG.Scalar.Geometry.AuxiliaryPrice

private local instance carrierConvolutionTameSFinite : SFinite phaseFrequencyMeasure := by
  unfold phaseFrequencyMeasure
  infer_instance

private local instance carrierConvolutionTameAddRightInvariant : phaseFrequencyMeasure.IsAddRightInvariant := by
  unfold phaseFrequencyMeasure
  infer_instance

open private carrierRescaledNorm carrierRescaledNorm_const_mul eLpNorm_cylinderMode_L2_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial
open private modeConjugateSymmetric_congr from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCoefficientReality
open private carrierRescaledNorm_order_mono from
  QG.Scalar.Geometry.AuxiliaryEstimates.Frozen.AuxCarrierAccelerationPrice

/-- An ordinary convolution multiplier can be represented in cylindrical
L² whenever its high rescaled norm is finite. This representation changes
neither its Fourier convolution nor its physical endpoint. -/
theorem eLpNorm_cylinderRescaledMode_convolution_physical_tame_le (a : CylinderL1) (v : CylinderL2)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) {r : ℕ} (hr : 3 ≤ r) {Ba Bv : ℝ}
    (hBa : 0 ≤ Ba) (hBv : 0 ≤ Bv) (hV₁ : MemLp (⇑v) 1 phaseFrequencyMeasure)
    (ha : ∀ t x, ‖(evalMode 0 (fun l ξ => a (l,ξ)) t x).re‖ ≤ Ba)
    (hv : ∀ t x, ‖(evalMode 0 (fun l ξ => v (l,ξ)) t x).re‖ ≤ Bv)
    (har : ModeConjugateSymmetric (fun l k => a (l,k)))
    (hvr : ModeConjugateSymmetric (fun l k => v (l,k)))
    (haH : carrierRescaledNorm ε r (fun l ξ => a (l,ξ)) < ∞)
    (hvH : carrierRescaledNorm ε r (fun l ξ => v (l,ξ)) < ∞) :
    let Ea := (carrierRescaledNorm ε r (fun l ξ => a (l,ξ))).toReal
    let Ev := (carrierRescaledNorm ε r (fun l ξ => v (l,ξ))).toReal
    let L := max 1 (Real.exp (Real.log (2 * ((2*r : ℕ) : ℝ)) * ((2*r : ℕ) : ℝ)^2))
    carrierRescaledNorm ε r (fun l k => cylinderConvolution a v (l,k)) ≤
      ‖((auxFourierNormalization : ℝ) : ℂ)‖ₑ⁻¹ *
        ((Fintype.card (Fin (2*r) → Option Index) : ℝ≥0∞) * 2^(2*r) *
          ENNReal.ofReal (L * (Ba * Ev + Ea * Bv))) := by
  intro Ea Ev L
  let f : ModeDensity := fun l k => a (l,k)
  have hfm (l : ℤ) : Measurable (f l) :=
    (Lp.stronglyMeasurable a).measurable.comp (measurable_const.prodMk measurable_id)
  have hA₂ : MemLp (⇑a) 2 phaseFrequencyMeasure := (eLpNorm_cylinderMode_L2_le ε r hfm).trans_lt haH
  let A := hA₂.toLp (⇑a)
  let F : ModeDensity := fun l k => A (l,k)
  let V : ModeDensity := fun l k => v (l,k)
  have hAe : ⇑A =ᵐ[phaseFrequencyMeasure] ⇑a := hA₂.coeFn_toLp
  have hA₁ : MemLp (⇑A) 1 phaseFrequencyMeasure := (Lp.memLp a).ae_eq hAe.symm
  have hAm (l : ℤ) : Measurable (F l) :=
    (Lp.stronglyMeasurable A).measurable.comp (measurable_const.prodMk measurable_id)
  have hVm (l : ℤ) : Measurable (V l) :=
    (Lp.stronglyMeasurable v).measurable.comp (measurable_const.prodMk measurable_id)
  have hAH : carrierRescaledNorm ε r F = carrierRescaledNorm ε r f :=
    eLpNorm_congr_ae (hAe.mono fun p hp => by simp only [cylinderRescaledMode, F, f, hp])
  have h3 (w : CylinderL2) (h : carrierRescaledNorm ε r (fun l k => w (l,k)) < ∞) :
      eLpNorm (cylinderWeightedMode 3 (fun l k => w (l,k))) 2 phaseFrequencyMeasure < ∞ :=
    (eLpNorm_cylinderWeightedMode_le_rescaled hε hε₁ 3 2
      (f := fun l k => w (l,k)) (fun l => (Lp.stronglyMeasurable w).measurable.comp
        (measurable_const.prodMk measurable_id))).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          ((carrierRescaledNorm_order_mono ε hr w).trans_lt h))
  have hA_H : carrierRescaledNorm ε r F < ∞ := hAH.trans_lt haH
  have hAsup (t : ℝ) (x : Space3) : ‖(evalMode 0 F t x).re‖ ≤ Ba := by
    rw [evalMode_congr_ae 0 t x (fun l => cylinder_ae_section hAe l)]
    exact ha t x
  have hT := eLpNorm_cylinderRescaledMode_product_le A v ε r hBa hBv hA₁ hV₁ (h3 A hA_H)
    (h3 v hvH) hAsup hv (modeConjugateSymmetric_congr (cylinder_ae_section hAe) har) hvr hA_H hvH
  let N := (auxFourierNormalization : ℂ)
  have hN₀ : ‖N‖ₑ ≠ 0 := enorm_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by
    dsimp [N, auxFourierNormalization]
    positivity))
  have hC := cylinderConvolutionRaw_ae_modeProduct (f := F) (g := V)
    (measurable_from_prod_countable_right hAm) (measurable_from_prod_countable_right hVm) hA₁ (Lp.memLp v)
  have hCV := (cylinderConvolution_ae a v).trans
    (EventuallyEq.of_eq (convolution_congr (ContinuousLinearMap.mul ℂ ℂ) hAe.symm EventuallyEq.rfl))
  have he : (fun p : PhaseFrequency => normalizedModeProduct F V p.1 p.2) =ᵐ[phaseFrequencyMeasure]
      fun p => N * cylinderConvolution a v p := by
    filter_upwards [hC, hCV] with p hp hc
    exact congrArg (N * ·) (hp.symm.trans hc.symm)
  have hN : carrierRescaledNorm ε r (normalizedModeProduct F V) =
      ‖N‖ₑ * carrierRescaledNorm ε r (fun l k => cylinderConvolution a v (l,k)) := by
    refine (eLpNorm_congr_ae (he.mono (fun p hp => ?_))).trans
      (carrierRescaledNorm_const_mul ε r N (fun l k => cylinderConvolution a v (l,k)))
    simp only [cylinderRescaledMode, hp]
  change carrierRescaledNorm ε r (normalizedModeProduct F V) ≤
    (Fintype.card (Fin (2*r) → Option Index) : ℝ≥0∞) * 2^(2*r) *
      ENNReal.ofReal (L * (Ba * Ev + (carrierRescaledNorm ε r F).toReal * Bv)) at hT
  rw [hAH, hN] at hT
  have h := mul_le_mul' (le_rfl : ‖N‖ₑ⁻¹ ≤ ‖N‖ₑ⁻¹) hT
  rw [← mul_assoc, ENNReal.inv_mul_cancel hN₀ enorm_ne_top, one_mul] at h
  exact h

end QG.Scalar.Geometry.AuxiliaryPrice
