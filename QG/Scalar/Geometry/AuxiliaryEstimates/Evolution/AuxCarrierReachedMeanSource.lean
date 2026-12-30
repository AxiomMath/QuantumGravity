import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout
import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderDivergence
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierMeanSourceBudget

/-! Read out the actual uncompressed Fourier forcing in the mean
equation and identify its periodic integration by parts. -/

noncomputable section
open Filter MeasureTheory QG.ScalarModel QG.Canonical
open scoped ENNReal NNReal Interval

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private rateEval from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedReadout
open private accelerationToCylinder_cutToRate from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderDivergence

private local instance carrierReachedMeanLpTwo : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
/-- The zero Fourier mode of the actual acceleration minus the flat lifted
wave term is the phase mean of the physical reduced flat forcing. -/
theorem carrierMeanReadout_reachedFlatForcing_eq {c : Constants} (P : ReducedTaylorData c)
    (s n : ℕ) (Q : ℝ) (x : Space3) (a : ReducedComponent → HarmonicLp 1)
    (u : CylinderReducedState) (j : ReducedComponent)
    (z : ℝ → ReducedComponent → ℝ) (w : ℝ → ReducedRate → ℝ)
    (m : ℝ → Axis → Index → ℝ)
    (ha : P.Fits s (configurationSources s n a u))
    (hz : ∀ θ i, z θ ∈ Metric.eball (0 : ReducedComponent → ℝ) (P.radius i))
    (hval : ∀ θ k, evalMode Q (sourceDensity s (configurationSources s n a u k)) θ x = (z θ k : ℂ))
    (hrate : ∀ θ k, evalMode Q (intersectionDensity s (sourceRate s n u k)) θ x = (w θ k : ℂ))
    (hderiv : ∀ θ i b,
      evalMode Q (intersectionDensity s (sourceRateDerivative s n Q u i (b,j))) θ x = (m θ i b : ℂ)) :
    let f := accelerationToCylinder s (cylinderReducedAcceleration P s n Q a u j)
    let U := f - ∑ i : Axis, cylinderCutDerivative Q n i (u (.inr (i.succ,j)))
    (carrierMeanReadout (fun l k => U (l,k)) x).re =
      carrierPhaseMean (2 * Real.pi) (fun θ => reducedFlatForcing c (z θ) j (w θ) (m θ)) := by
  let V := cylinderReducedAcceleration P s n Q a u j
  let W := ∑ i : Axis, sourceRateDerivative s n Q u i (i.succ,j)
  intro f U
  have hU : U = accelerationToCylinder s (V-W) := by
    change accelerationToCylinder s V - _ = _
    rw [map_sub]
    congr 1
    symm
    simp only [W, map_sum, sourceRateDerivative, accelerationToCylinder_cutToRate, cylinderCut_cutDerivative]
  let g := intersectionDensity s (V-W)
  have hread : (carrierMeanReadout (fun l k => U (l,k)) x).re = (carrierMeanReadout g x).re := by
    rw [hU]
    exact congrArg Complex.re (carrierMeanReadout_congr
      (cylinder_ae_section (accelerationToCylinder_ae s (V-W)) 0) x)
  rw [hread, ← carrierPhaseMean_evalMode Q g x
    (fun l => (intersectionDensity_measurable s _ l).aestronglyMeasurable)
    ((modeSourceNorm_order_mono (Nat.zero_le s) 1 g).trans_lt
      ((modeSourceNorm_intersectionDensity_le_one s (V-W)).trans_lt enorm_lt_top))]
  congr 1
  funext θ
  let E := rateEval s Q θ x
  have hV : E V = (reducedAcceleration c (z θ) j (w θ) (m θ) : ℂ) :=
    eval_cylinderReducedAcceleration P s n Q θ x a u j (z θ) (w θ) (m θ)
      ha (hz θ) (hval θ) (hrate θ) (hderiv θ)
  have hW : E W = (∑ i : Axis, (m θ i i.succ : ℂ)) := by
    rw [show W = _ from rfl, map_sum]
    exact Finset.sum_congr rfl fun i _ => hderiv θ i i.succ
  change (E (V-W)).re = _
  rw [map_sub, hV, hW, ← Complex.ofReal_sum, ← Complex.ofReal_sub]
  exact Complex.ofReal_re _

end QG.Scalar.Geometry.AuxiliaryPrice
