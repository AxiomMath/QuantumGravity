import QG.Scalar.Measurements.Area.Focusing.AreaFocusingOriginalJacobi
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingOpticalContraction

/-! Covariant differentiation of the original Jacobi columns in the transported screen. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open scoped ContDiff Topology Matrix

namespace QG.Scalar.Laboratory

open private connectionAlong_comm from QG.Scalar.Geometry.Spacetime.NormalGaussVariation
open private metricPair_zero_left from QG.Scalar.Measurements.Area.Focusing.AreaFocusingOpticalContraction

private def tidalVector (g : Metric4) (p k j : Four) : Four :=
  ∑ a, (affineTidalMatrix g p k *ᵥ at4 j) a • unit4 a

/-- The screen coefficient of an original angular Jacobi column
differentiates twice by the transported covariant product rule. -/
theorem signedRay_screenJacobi {g : Metric4} {U W : Rays} {N : Set Space3}
    {O : Set Four} {l b : ℝ} (hN : IsOpen N) (hO : IsOpen O)
    (hSym : ∀ p ∈ O, (g p).IsSymm)
    (hU : ContDiffOn ℝ 2 (fun p : Space3 × ℝ => U p.1 p.2) (N ×ˢ Ioo l b))
    (hW : ContDiffOn ℝ 2 (fun p : Space3 × ℝ => W p.1 p.2) (N ×ˢ Ioo l b))
    (hRay : ∀ n ∈ N, ∀ t ∈ Ioo l b, HasDerivAt (U n) (W n t) t ∧
      HasDerivAt (W n) (-connectionAlong g (U n t) (W n t) (W n t)) t)
    {n : Space3} (hn : n ∈ N) {t : ℝ} (ht : t ∈ Ioo l b) (hp : U n t ∈ O)
    (hInv : IsUnit (g (U n t)).det)
    (hMetric : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) (U n t))
    (hΓ : ∀ a i j, DifferentiableAt ℝ (fun x => connection g x a i j) (U n t))
    {S : ℝ → Four}
    (hS : HasDerivAt S (-connectionAlong g (U n t) (W n t) (S t)) t)
    (v : Space3) :
    let J (r : ℝ) := fderiv ℝ (fun m => U m r) n v
    let B (r : ℝ) := fderiv ℝ (fun m => W m r) n v + connectionAlong g (U n r) (J r) (W n r)
    HasDerivAt (fun r => metricPair (g (U n r)) (S r) (J r))
      (metricPair (g (U n t)) (S t) (B t)) t ∧
    HasDerivAt (fun r => metricPair (g (U n r)) (S r) (B r))
      (metricPair (g (U n t)) (S t) (tidalVector g (U n t) (W n t) (J t))) t := by
  intro J B
  have hJ : HasDerivAt J (fderiv ℝ (fun m => W m t) n v) t := (signedRay_angularJacobi hN hU hW hRay hn ht hΓ v 0).1
  have hCov := connectionAlong_comm (Filter.Eventually.mono (hO.mem_nhds hp) hSym) (W n t) (J t)
  have hFirst := hasDerivAt_metricPair_covariant hO hSym hp hInv hMetric (hRay n hn t ht).1 hS hJ
  refine ⟨?_,?_⟩
  · simpa only [neg_add_cancel, B, hCov, metricPair_zero_left, zero_add] using hFirst
  have hCoord (i : Index) := (signedRay_angularJacobi hN hU hW hRay hn ht hΓ v i).2
  have hDeriv : HasDerivAt B
      (tidalVector g (U n t) (W n t) (J t) - connectionAlong g (U n t) (W n t) (B t)) t := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hCoord i).smul_const (unit4 i))
    simpa only [QG.Scalar.Geometry.Gauge.unit_expansion, tidalVector,
      sub_smul, Finset.sum_sub_distrib] using h
  have hSecond := hasDerivAt_metricPair_covariant hO hSym hp hInv hMetric
    (hRay n hn t ht).1 hS hDeriv
  simpa only [neg_add_cancel, sub_add_cancel, metricPair_zero_left, zero_add] using hSecond

end QG.Scalar.Laboratory
