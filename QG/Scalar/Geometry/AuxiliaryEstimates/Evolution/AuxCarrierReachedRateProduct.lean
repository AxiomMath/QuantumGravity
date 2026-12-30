import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledLeibniz
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout

/-! Identify the exact quadratic rate source and the physical readout
of the analytic coefficient used in projected carrier fluxes. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private cylinder_ae_of_mode from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCompressedReadout
open private sourceEval coefficientTail_eval from
  QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout

/-- The quadratic harmonic source, returned to cylindrical L², is
the normalized product of the same reached rates. -/
theorem accelerationToCylinder_rateProductL2_cut_ae (s n : ℕ) (v w : CylinderL2) :
    ⇑(accelerationToCylinder s (rateProductL2 s (cylinderCutToRate s n v) (cylinderCutToRate s n w)))
      =ᵐ[phaseFrequencyMeasure] fun p =>
        normalizedModeProduct (carrierCutJetDensity n v) (carrierCutJetDensity n w) p.1 p.2 := by
  let V := cylinderCutToRate s n v
  let W := cylinderCutToRate s n w
  let T := rateProductL2 s V W
  have hV (l : ℤ) := (cylinderCutToRate_density s n v l).trans
    (cylinder_ae_section (carrierCutJetDensity_ae n v).symm l)
  have hW (l : ℤ) := (cylinderCutToRate_density s n w l).trans
    (cylinder_ae_section (carrierCutJetDensity_ae n w).symm l)
  have hId := normalizedModeProduct_congr_ae hV hW
  exact (accelerationToCylinder_ae s T).trans (cylinder_ae_of_mode (intersectionDensity_measurable s T)
    (normalizedModeProduct_measurable (carrierCutJetDensity_measurable n v) (carrierCutJetDensity_measurable n w))
    (fun l => (rateProductL2_density s V W l).trans (EventuallyEq.of_eq (congrFun hId l))))

/-- The actual quadratic source has the high rescaled Fourier bound
with the physical suprema of its two reached rate factors. -/
theorem eLpNorm_cylinderRescaledMode_reachedRateProduct_le
    (s n : ℕ) (v w : CylinderL2) (ε : ℝ) (r : ℕ) {Bv Bw : ℝ}
    (hBv : 0 ≤ Bv) (hBw : 0 ≤ Bw)
    (hv : ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n v (l,ξ)) t x).re‖ ≤ Bv)
    (hw : ∀ t x, ‖(evalMode 0 (fun l ξ => cylinderCut n w (l,ξ)) t x).re‖ ≤ Bw)
    (hvr : ModeConjugateSymmetric (carrierCutJetDensity n v))
    (hwr : ModeConjugateSymmetric (carrierCutJetDensity n w)) :
    let T := accelerationToCylinder s (rateProductL2 s (cylinderCutToRate s n v) (cylinderCutToRate s n w))
    let Ev := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n v (l,ξ))) 2 phaseFrequencyMeasure).toReal
    let Ew := (eLpNorm (cylinderRescaledMode ε r (fun l ξ => cylinderCut n w (l,ξ))) 2 phaseFrequencyMeasure).toReal
    let L := max 1 (Real.exp (Real.log (2 * ((2*r : ℕ) : ℝ)) * ((2*r : ℕ) : ℝ)^2))
    eLpNorm (cylinderRescaledMode ε r (fun l k => T (l,k))) 2 phaseFrequencyMeasure ≤
      (Fintype.card (Fin (2*r) → Option Index) : ℝ≥0∞) * 2^(2*r) * ENNReal.ofReal (L * (Bv * Ew + Ev * Bw)) := by
  intro T Ev Ew L
  have hA : cylinderRescaledMode ε r (fun l k => T (l,k)) =ᵐ[phaseFrequencyMeasure]
      cylinderRescaledMode ε r (normalizedModeProduct (carrierCutJetDensity n v) (carrierCutJetDensity n w)) :=
    (accelerationToCylinder_rateProductL2_cut_ae s n v w).mono fun p hp => by
      change T (p.1,p.2) = _ at hp
      simp only [cylinderRescaledMode, hp]
  rw [eLpNorm_congr_ae hA]
  exact eLpNorm_cylinderRescaledMode_cutRateProduct_le n v w ε r hBv hBw hv hw hvr hwr

/-- The coefficient density in the projected convolution reads out the
physical coefficient increment, with the Fourier normalization factor. -/
theorem evalMode_normalizedCylinderCoefficient_reachedTail {c : Constants} (P : ReducedTaylorData c)
    (s : ℕ) (Q θ : ℝ) (x : Space3) (A : ReducedComponent → HarmonicLp 1) (hA : P.Fits s A)
    (z : ReducedComponent → ℝ)
    (hread : ∀ j, evalMode Q (sourceDensity s (A j)) θ x = (z j : ℂ))
    (i : ReducedCoefficient) (hz : z ∈ Metric.eball (0 : ReducedComponent → ℝ) (P.radius i)) :
    let B := coefficientTail P s A i
    let a := normalizedCylinderCoefficient s B
    evalMode Q (fun l k => a (l,k)) θ x =
      (auxFourierNormalization : ℂ) * ((reducedCoefficient c i z - reducedCoefficient c i 0 : ℝ) : ℂ) := by
  intro B a
  have hT := coefficientTail_eval P s Q θ x hA z hread i hz
  have he : evalMode Q (sourceDensity s B) θ x =
      ((reducedCoefficient c i z - reducedCoefficient c i 0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub]
    exact eq_sub_of_add_eq' hT
  rw [evalMode_congr_ae Q θ x (fun l => cylinder_ae_section (normalizedCylinderCoefficient_ae s B) l),
    evalMode_const_mul, he]

end QG.Scalar.Geometry.AuxiliaryPrice
