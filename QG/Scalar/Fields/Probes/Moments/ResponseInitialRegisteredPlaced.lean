import QG.Scalar.Integration.ClockLines.RegisteredPlacedBins
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEnergyProjection

/-! The active bins supply a dimensionless shell-energy band on the original cut put. -/

noncomputable section
open MeasureTheory QG.ScalarModel QG.ScalarModel.BH

namespace QG.Scalar.Fields

open QG.Scalar.Microscopic QG.Scalar.Integration
open private energy_wave kineticBand from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEnergyProjection
open private lateLeg from QG.Scalar.BlackHoles.Microscopic.Clocks.LateProjection

set_option autoImplicit false

/-- Recover the placed shell band on the actual cut put from the original active-bin
intertwining. -/
theorem response_registered_clock_cutPut_band {c : Constants} {x : Realized c}
    {f : Factors x} {J : ℝ} (d : QG.Canonical.BH.HighClock x f J)
    {G : QG.Canonical.ClockEntry.Bins} (bins : RegisteredClockBlocks.ActiveBins d G)
    (floor : 12 ≤ r d.s.floor) :
    ∀ j ≥ d.s.floor, ∀ u : (d.H j).E, ∀ n, ∀ᵐ k ∂volume, ∀ σ,
      x.F.wave n (OpeningSourceBands.cutPut d j u) k σ ≠ 0 →
        Body.energy c k ∈ Set.Icc ((1/4 : ℝ) * r j) (4 * r j) := by
  intro j hj u n
  let v := OpeningSourceBands.cutPut d j u
  have hv := RegisteredClockBlocks.active_energy d bins floor hj (lateLeg d j u)
  have hw := energy_wave (x := x) ((1/4 : ℝ) * r j) (4 * r j) n v
  have hFix : x.F.energy.P (kineticBand c ((1/4 : ℝ) * r j) (4 * r j)) v = v := by
    simpa only [v, OpeningSourceBands.cutPut, kineticBand, QG.Scalar.Binding.MovingShiftGraph.kineticBand, mul_assoc] using hv
  rw [hFix] at hw
  filter_upwards [hw] with k hk σ hn
  by_contra h
  rw [ite_eq_right h] at hk
  exact hn (congrFun hk σ)

end QG.Scalar.Fields
