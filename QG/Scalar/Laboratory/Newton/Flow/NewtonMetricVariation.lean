import QG.Scalar.Laboratory.Newton.Flow.NewtonMetricTest
import QG.Scalar.Laboratory.Newton.Flow.NewtonMonomialHolder

/-! Variation of the rate coefficient in the free direction has
a uniform pointwise bound at every positive test dilation. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry Geometry.Dirichlet
open Scattering
open private coefficientValue coefficientMul coefficientMul_ae rateL2Pair
  rateL2Pair_coefficientMul coefficientValue_fderiv fderiv_bilinear_apply
  from QG.Scalar.Geometry.Dirichlet.MonomialSlope
open private monomial_sup monomial_holder coefficient_uniform
  from QG.Scalar.Laboratory.Newton.Flow.NewtonMonomialHolder

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private theorem metric_variation (c : Constants) (i j : RateIndex)
    {C : FieldInput → ℝ × ScalarCompletion 2} (hc : AnalyticAt ℝ C 0)
    (he : ∀ᶠ z in 𝓝 0, ∀ x, rateEntry c (fieldValues c z x) i j = coefficientValue x (C z)) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ z in 𝓝 0, ∀ {s : ℝ} (hs : 0 < s) {v : Amp} (hv : SmoothEnergy v)
      (x : Space3),
      |coefficientValue x (fderiv ℝ C z (coordinates 2 v,0))| ≤
        K * ‖newtonPhaseDilation hs (trialStrongPoint (hv 2))‖ := by
  obtain ⟨d,hd,hdf⟩ := fieldRateCoefficient_metric_deriv c i j
  choose K hK hTest using newton_metric_test c
  choose M hM hBound using fun l => coefficient_uniform (hd l)
  refine ⟨∑ l, M l * K l, Finset.sum_nonneg (fun l _ => mul_nonneg (hM l).le (hK l).le), ?_⟩
  filter_upwards [eventually_all.mpr hBound,he.eventually_nhds,hc.eventually_analyticAt,hdf]
    with z hz hEq hcz hdz s hs v hv x
  let q := coordinates 2 v
  have hCoeff : coefficientValue x (fderiv ℝ C z (q,0)) =
      ∑ l, d l z x * scalarValue x (freeMetric c l q) :=
    coefficientValue_fderiv (C := C) (v := (q,0))
      (f := fun p x => rateEntry c (fieldValues c p x) i j)
      hcz.differentiableAt (hEq.mono fun _ h => h x) (hdz q x)
  rw [hCoeff, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul,mul_assoc]
  exact mul_le_mul (hz l x) (hTest l hs hv x) (abs_nonneg _) (hM l).le

end QG.Scalar.Laboratory
