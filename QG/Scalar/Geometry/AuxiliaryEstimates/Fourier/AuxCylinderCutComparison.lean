import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderConvolution
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderCutLimit

/-! Comparing compressed operators on a rate admitting its uncut
physical derivative. Every projection error is an ordinary high-frequency
tail of a specific uncut quantity. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical

namespace QG.Scalar.Geometry.AuxiliaryPrice

theorem cylinderCutDerivative_eq_cut_of_ae (Q : ℝ) (n : ℕ) (i : Axis)
    (u d : CylinderL2) (hd : ⇑d =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i u) :
    cylinderCutDerivative Q n i u = cylinderCut n d ∧
      cylinderCutDerivative Q n i (cylinderCut n u) = cylinderCut n d := by
  constructor
  · apply Lp.ext
    filter_upwards [cylinderCutDerivative_ae Q n i u, cylinderCut_ae n d, hd] with p hu hp hdp
    by_cases hin : p ∈ cylinderCutSet n <;> simp [hu, hp, hin, hdp, cylinderDerivativeDensity]
  · apply Lp.ext
    filter_upwards [cylinderCutDerivative_ae_uncut Q n i u, cylinderCut_ae n u, cylinderCut_ae n d, hd]
      with p hp hu hdcut hdp
    by_cases hin : p ∈ cylinderCutSet n <;> simp [hp, hu, hdcut, hin, hdp, cylinderDerivativeDensity]

private theorem norm_cylinderCut_apply_le (n : ℕ) (u : CylinderL2) : ‖cylinderCut n u‖ ≤ ‖u‖ :=
  ((cylinderCut n).le_opNorm u).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (cylinderCut_norm n) (norm_nonneg u))

theorem norm_cylinderCut_compression_sub_le (n : ℕ) (B : CylinderL2 →L[ℂ] CylinderL2)
    (u : CylinderL2) :
    ‖cylinderCut n (B (cylinderCut n u)) - B u‖ ≤
      ‖cylinderCut n (B u) - B u‖ + ‖B‖ * ‖cylinderCut n u - u‖ := by
  let P := cylinderCut n
  have h : P (B (P u)) - B u = (P (B u) - B u) + P (B (P u - u)) := by
    rw [B.map_sub, P.map_sub]
    abel
  rw [h]
  exact (norm_add_le _ _).trans
    (add_le_add le_rfl ((norm_cylinderCut_apply_le n _).trans (B.le_opNorm _)))

/-- A single principal entry has separate coefficient and Fourier-tail
prices. The same uncut derivative can be used for every cutoff. -/
theorem norm_cylinderCut_principal_sub_le (Q : ℝ) (n : ℕ) (i : Axis)
    (A B : CylinderL1) (u d : CylinderL2)
    (hd : ⇑d =ᵐ[phaseFrequencyMeasure] cylinderDerivativeDensity Q i u) :
    ‖cylinderCut n (cylinderConvolution A (cylinderCutDerivative Q n i (cylinderCut n u))) -
        cylinderConvolution B d‖ ≤
      ‖cylinderCut n (cylinderConvolution B d) - cylinderConvolution B d‖ +
      ‖B‖ * ‖cylinderCut n d - d‖ + ‖A - B‖ * ‖d‖ := by
  let P := cylinderCut n
  rw [(cylinderCutDerivative_eq_cut_of_ae Q n i u d hd).2]
  have h :
      P (cylinderConvolution A (P d)) - cylinderConvolution B d =
        (P (cylinderConvolution B (P d)) - cylinderConvolution B d) +
        P (cylinderConvolution (A - B) (P d)) := by
    rw [map_sub, sub_apply, P.map_sub]
    abel
  rw [h]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · exact (norm_cylinderCut_compression_sub_le n (cylinderConvolution B) d).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (cylinderConvolution_norm_le B) (norm_nonneg _)))
  · exact (norm_cylinderCut_apply_le n _).trans (((cylinderConvolution (A - B)).le_opNorm _).trans
      (mul_le_mul (cylinderConvolution_norm_le (A - B)) (norm_cylinderCut_apply_le n d)
        (norm_nonneg _) (norm_nonneg _)))

end QG.Scalar.Geometry.AuxiliaryPrice
