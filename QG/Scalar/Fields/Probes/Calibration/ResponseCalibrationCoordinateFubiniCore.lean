import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledMiddleSpan
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationOrientedFive
import Mathlib.MeasureTheory.Integral.Pi

/-! An absolutely integrable finite product of incident columns through a measured density. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields

private theorem coordinateFubini {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype ι] {ν : Measure X} {μ : Measure Y} [SigmaFinite ν] [SigmaFinite μ]
    (K : X → ℂ) (hK : Integrable K ν)
    (F : ι → Y × X → ℂ) (hF : ∀ i, AEStronglyMeasurable (F i) (μ.prod ν))
    (G : ι → Y → ℝ) (hG : ∀ i, Integrable (G i) μ)
    (hFG : ∀ i y x, ‖F i (y,x)‖ ≤ G i y) :
    let μs := Measure.pi (fun _ : ι => μ)
    let T (p : (ι → Y) × X) := K p.2 * ∏ i, F i (p.1 i, p.2)
    Integrable T (μs.prod ν) ∧
      Integrable (fun x => K x * ∏ i, (∫ y, F i (y,x) ∂μ)) ν ∧
      (∫ y, ∫ x, K x * ∏ i, F i (y i,x) ∂ν ∂μs) =
        ∫ x, K x * ∏ i, (∫ y, F i (y,x) ∂μ) ∂ν := by
  intro μs T
  have hT : AEStronglyMeasurable T (μs.prod ν) := by
    refine hK.aestronglyMeasurable.comp_snd.mul ?_
    exact Finset.aestronglyMeasurable_fun_prod _ fun i _ =>
      (hF i).comp_quasiMeasurePreserving
        (QuasiMeasurePreserving.prodMap (Measure.quasiMeasurePreserving_eval (fun _ : ι => μ) i)
          (Measure.QuasiMeasurePreserving.id ν))
  have hDom : Integrable (fun p : (ι → Y) × X => (∏ i, G i (p.1 i)) * ‖K p.2‖) (μs.prod ν) :=
    (Integrable.fintype_prod hG).mul_prod hK.norm
  have hInt : Integrable T (μs.prod ν) := hDom.mono' hT (ae_of_all _ fun p => by
    change ‖K p.2 * ∏ i, F i (p.1 i, p.2)‖ ≤ _
    rw [norm_mul, norm_prod, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hFG i (p.1 i) p.2))
      (norm_nonneg _))
  have hProd (x : X) : (∫ y, T (y,x) ∂μs) =
      K x * ∏ i, (∫ y, F i (y,x) ∂μ) := by
    change (∫ y, K x * ∏ i, F i (y i,x) ∂μs) = _
    rw [integral_const_mul, integral_fintype_prod_eq_prod (fun i y => F i (y,x))]
  refine ⟨hInt, hInt.integral_prod_right.congr (ae_of_all _ hProd), ?_⟩
  calc
    _ = ∫ p, T p ∂μs.prod ν := (integral_prod _ hInt).symm
    _ = ∫ x, ∫ y, K x * ∏ i, F i (y i,x) ∂μs ∂ν := integral_prod_symm _ hInt
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ hProd

end QG.Scalar.Fields
