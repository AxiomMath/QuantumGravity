import QG.Scalar.Measurements.Stations.Rays.StationRayCayley
import QG.Scalar.Measurements.Stations.Rays.StationRayParts
import QG.Scalar.Measurements.Area.Traces.RadialEnergy

/-! The opposite-weight factor of a radial harmonic in L². -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open Area.Cone
open private scaledMoment scaledMoment_hasDerivAt RadialEnergyData.momentInt
  from QG.Scalar.Measurements.Area.Traces.RadialEnergy
open private stationRay_residual_intervalIntegrable from
  QG.Scalar.Measurements.Stations.Rays.StationRayCayley

set_option autoImplicit false

private theorem stationRay_residual_norm {d : ℝ} (hd : 0 < d) (n : ℕ) {f : ℝ → ℝ}
    (hf : RadialEnergyData n f) (hOff : ∀ r > d, f r = 0) :
    (∫ r in (0:ℝ)..d, (f r - (n:ℝ)*scaledMoment n f r)^2) =
      ∫ r in (0:ℝ)..d, (lowerAll n f r)^2 := by
  induction n generalizing f with
  | zero => simp [lowerAll]
  | succ n ih =>
    have hg : RadialEnergyData n (lower (n+1) f) := by
      simpa using hf.lower (Nat.succ_pos n)
    have hgOff (r : ℝ) (hr : d < r) : lower (n+1) f r = 0 :=
      lower_zero_above (n+1) (Nat.succ_pos n) hd.le hOff hr
    rw [Nat.cast_succ]
    exact (stationRayCayley n hf hd hOff).symm.trans (ih hg hgOff)

/-- The terminal residual pairs with the opposite-weight derivative and
has the squared interval norm of the fully lowered radial profile. -/
theorem stationRayFactor {d : ℝ} (hd : 0 < d) (n : ℕ) {f : ℝ → ℝ}
    (hf : RadialEnergyData n f) (hOff : ∀ r > d, f r = 0) :
    ∃ g : ℝ → ℝ, MemLp g 2 (volume.restrict (Ioo (0:ℝ) d)) ∧
      (∫ r in (0:ℝ)..d, (g r)^2) = (∫ r in (0:ℝ)..d, (lowerAll n f r)^2) ∧
      ∀ W : ℝ → ℝ, ContDiff ℝ ∞ W → (∃ δ > (0:ℝ), ∀ r < δ, W r = 0) →
        (∫ r in (0:ℝ)..d, f r * deriv W r) =
          ∫ r in (0:ℝ)..d, g r * (deriv W r + (n:ℝ)*(W r/r)) := by
  let g (r : ℝ) := f r - (n:ℝ) * scaledMoment n f r
  refine ⟨g, ?_, stationRay_residual_norm hd n hf hOff, fun _ hW h₀ =>
    stationRayParts hd n hf hOff hW h₀⟩
  have hP : ContinuousOn (scaledMoment n f) (Ioi 0) := by
    intro r hr
    exact (scaledMoment_hasDerivAt hf.smooth.continuousOn
      (RadialEnergyData.momentInt hf) hr).continuousAt.continuousWithinAt
  have hG : ContinuousOn g (Ioi 0) := hf.smooth.continuousOn.sub (continuousOn_const.mul hP)
  exact (memLp_two_iff_integrable_sq
    ((hG.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo)).2
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hd.le).1
      (stationRay_residual_intervalIntegrable hf hd hOff))

end QG.Scalar.Measurements.Stations
