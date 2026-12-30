import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderMatrixDifference
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxResidualModes

/-! Ordinary convolution and its physical Fourier readout on the uncut densities. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private eLpNorm_cylinderMode_L1_eq from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

private theorem modeSections_measurable {v : PhaseFrequency → ℂ} (hv : Measurable v) (l : ℤ) :
    Measurable (fun k : Space3 => v (l,k)) :=
  hv.comp (measurable_const.prodMk measurable_id)

private theorem modeSections_L1 {v : PhaseFrequency → ℂ} (hm : Measurable v)
    (h : MemLp v 1 phaseFrequencyMeasure) :
    modeSourceNorm 0 1 (fun l k => v (l,k)) < ∞ :=
  (eLpNorm_cylinderMode_L1_eq _ (modeSections_measurable hm)).symm.trans_lt h.eLpNorm_lt_top

set_option maxHeartbeats 900000 in
/-- After the fixed Fourier normalization, the exact convolution of the
original coefficient and rate evaluates to the pointwise product. -/
theorem evalMode_cylinderConvolution (Q θ : ℝ) (x : Space3) (A : CylinderL1)
    (v : CylinderL2) (hv : MemLp (⇑v) 1 phaseFrequencyMeasure) :
    (auxFourierNormalization : ℂ) * evalMode Q (fun l k => cylinderConvolution A v (l,k)) θ x =
      evalMode Q (fun l k => A (l,k)) θ x * evalMode Q (fun l k => v (l,k)) θ x := by
  have hA := (Lp.stronglyMeasurable A).measurable
  have hm := (Lp.stronglyMeasurable v).measurable
  let f : ModeDensity := fun l k => A (l,k)
  let g : ModeDensity := fun l k => v (l,k)
  have hProd : ⇑(cylinderConvolution A v) =ᵐ[phaseFrequencyMeasure]
      fun p => modeProduct f g p.1 p.2 :=
    (cylinderConvolution_ae A v).trans
      (cylinderConvolutionRaw_ae_modeProduct (f := f) (g := g) hA hm (Lp.memLp A) (Lp.memLp v))
  rw [evalMode_congr_ae Q θ x (cylinder_ae_section hProd)]
  obtain ⟨hAi,hAs⟩ := modeSourceNorm_L1_integrable (f := f)
    (fun l => (modeSections_measurable hA l).aestronglyMeasurable) (modeSections_L1 hA (Lp.memLp A))
  obtain ⟨hvi,hvs⟩ := modeSourceNorm_L1_integrable (f := g)
    (fun l => (modeSections_measurable hm l).aestronglyMeasurable) (modeSections_L1 hm hv)
  exact evalMode_modeProduct Q θ x hAi hvi hAs hvs

set_option maxHeartbeats 900000 in
theorem cylinderConvolution_L1 (A : CylinderL1) (v : CylinderL2)
    (hv : MemLp (⇑v) 1 phaseFrequencyMeasure) :
    MemLp (⇑(cylinderConvolution A v)) 1 phaseFrequencyMeasure := by
  have hA := (Lp.stronglyMeasurable A).measurable
  have hm := (Lp.stronglyMeasurable v).measurable
  let f : ModeDensity := fun l k => A (l,k)
  let g : ModeDensity := fun l k => v (l,k)
  have hProd : ⇑(cylinderConvolution A v) =ᵐ[phaseFrequencyMeasure]
      fun p => modeProduct f g p.1 p.2 :=
    (cylinderConvolution_ae A v).trans
      (cylinderConvolutionRaw_ae_modeProduct (f := f) (g := g) hA hm (Lp.memLp A) (Lp.memLp v))
  have hF := modeSections_L1 hA (Lp.memLp A)
  have hG := modeSections_L1 hm hv
  have hL := (modeProduct_L1 (s := 0) (f := f) (g := g) (modeSections_measurable hA)
      (modeSections_measurable hm)).trans_lt (by
        simp only [pow_zero, ENNReal.ofReal_one, one_mul]
        exact ENNReal.mul_lt_top hF hG)
  have hM := modeProduct_measurable (f := f) (g := g) (modeSections_measurable hA) (modeSections_measurable hm)
  have hMem : MemLp (fun p : PhaseFrequency => modeProduct f g p.1 p.2) 1 phaseFrequencyMeasure :=
    (eLpNorm_cylinderMode_L1_eq _ hM).trans_lt hL
  exact hMem.ae_eq hProd.symm

end QG.Scalar.Geometry.AuxiliaryPrice
