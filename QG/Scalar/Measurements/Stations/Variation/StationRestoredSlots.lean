import QG.Scalar.Measurements.Stations.Variation.StationEquatorRestart
import QG.Scalar.Fields.Peierls.WaitStationaryLabelBoundary

/-! Vanishing of all restored slice slots from one zero incident amplitude. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open Fields QG.Scalar.Laboratory QG.Boson QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Canonical.BH.RegularFlow

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {z : Label}

open private boundedReal_amp norm_congr from QG.Scalar.Geometry.Flow.Composition

private theorem inverse_zero_iff (S : Tangent) {f : Amp} (hf : Amplitude f) :
    ampLp (S.inverse f) = 0 ↔ normAmp f = 0 := by
  obtain ⟨K,_,hK⟩ := tangentBound_exists S
  have hi := boundedReal_amp S.continuous.2 hf
  rw [← norm_eq_zero,ampLp_norm hi]
  constructor
  · intro h
    have hle := (hK _ hi).1
    rw [norm_congr (S.onto f hf).1,h,mul_zero] at hle
    exact hle.antisymm (Real.sqrt_nonneg _)
  · intro h
    have hle := (hK _ hf).2
    rw [h,mul_zero] at hle
    exact hle.antisymm (Real.sqrt_nonneg _)

private theorem coordinates_of_zero {w : Amp} (hw : AmpCore c w)
    (h : normAmp (toAmp c w) = 0) : coordinates 2 w = 0 := by
  have he : w =ᵐ[volume] 0 := by
    filter_upwards [Measure.ae_ne volume (0 : Space3),norm_eq_zero_ae hw.2 h] with k hk he
    have hp : 0 < c.hbar * ‖k‖ := mul_pos c.quantum (norm_pos_iff.mpr hk)
    change (Real.sqrt (c.hbar * ‖k‖))⁻¹ • w k = 0 at he
    exact (smul_eq_zero.mp he).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr hp).ne')
  exact (Canonical.SmallBranch.coordinates_congr (hw.1 2) (x_zero 2) he).trans (coordinates_zero 2)

/-- Compare two dates through the very integral retained by SignedGreen.
A zero input fixes both the free direction and the derivative of the
stationary lift to zero, pointwise in the physical chart. -/
theorem stationRestored_slots (B : StationaryEnergy c) (y : Amp) (S T : Tangent)
    {v w : Amp} (hv : AmpCore c v) (hw : AmpCore c w)
    (hs : -ampLp (S.inverse (toAmp c v)) = -ampLp (T.inverse (toAmp c w)))
    (hzero : normAmp (toAmp c v) = 0) (p : FieldInput) (r : Space3) :
    let V := stationarySliceChartDirection B y w
    sliceChartMetricTangent c p V r = 0 ∧ sliceChartScalarTangent V r = 0 := by
  have he := neg_injective hs
  have hw₀ := (inverse_zero_iff T hw.2).mp
    (he.symm.trans ((inverse_zero_iff S hv.2).mpr hzero))
  have hV : stationarySliceChartDirection B y w = 0 := by
    simp [stationarySliceChartDirection,coordinates_of_zero hw hw₀]
  rw [hV]
  constructor
  · ext i j
    simp [sliceChartMetricTangent]
  · simp [sliceChartScalarTangent]

end QG.Scalar.Measurements.Stations
