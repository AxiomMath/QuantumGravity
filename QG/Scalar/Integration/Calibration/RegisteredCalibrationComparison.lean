import QG.Scalar.Integration.Calibration.RegisteredCalibrationSmallLoss
import QG.Scalar.Integration.Placement.RegisteredRadialGraph
import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationRegistration
import QG.Scalar.Fields.Returns.Sharp.SharpReturnInstalledGraphs
import QG.Scalar.Fields.Probes.Moments.ResponseSlopeDomains

/-! The spectral identification uses the particle calibration in
reverse and the six radial maps in their physical order. Both fitted
energy graphs now take arbitrarily small positive slack. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredCalibration

open ScalarModel Canonical.RadialDelay Scattering Scattering.ParticleCalibration
open Boson Fields Witness QG.Spectral QG.Approximation
open Scattering.RadialRegistration (base Calibrated)

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {c : Constants} {W : Windows} {start D : ℝ} {first : ℕ} {T : Table c}
    {axes : WeightedAxes} {m k : ℕ → ℕ}

private theorem loss {H : Hilbert} {E : Spectrum H} {U : Unitary H H} (he : E.nonnegative)
    (h : ∀ t, 0 ≤ t → PowerOrderOn E U univ t t) : SmallGraphLoss E U := by
  intro t ht ε hε
  obtain ⟨C, hC, priced⟩ := h t ht
  refine ⟨C, hC, fun v w hw => ?_⟩
  obtain ⟨u, hu, hub⟩ := powerMono he (le_add_of_nonneg_right hε.le) hw
  obtain ⟨z, hz, hzb⟩ := priced v (mem_univ _) u hu
  exact ⟨z, hz, hzb.trans (mul_le_mul_of_nonneg_left hub hC)⟩

theorem factors (P : Calibration c W start D first T)
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws axes m)
    (o : OperatingData completedHilbert) {u : Packets (finalCut F p o)} {A : CollisionData}
    (hp : F.particle = P.particle)
    (h : Calibrated u A (registeredFactors F p o) W start) :
    let x := finalCut F p o
    let f := registeredFactors F p o
    (SmallGraphLoss x.F.energy f.particle ∧ SmallGraphLoss x.F.energy f.particle.symm) ∧
      (SmallGraphLoss x.F.energy f.radial ∧ SmallGraphLoss x.F.energy f.radial.symm) := by
  intro x f
  let U : Unitary (base c).H (base c).H := F.particle.map
  have he : U = P.particle.map := congrArg FactorMap.map hp
  have particle : SmallGraphLoss (base c).F.energy U ∧ SmallGraphLoss (base c).F.energy U.symm := by
    rw [he]
    exact smallLoss P
  obtain ⟨R, hR⟩ := h.radial
  have hr (t : ℝ) (ht : 0 ≤ t) := registeredRadialProduct_power F p o R (hR false) ht
  have hE : x.F.energy.nonnegative := (elementaryBoundary c).free.positive
  exact ⟨particle, loss hE (fun t ht => (hr t ht).1), loss hE (fun t ht => (hr t ht).2)⟩

theorem energyMap (P : Calibration c W start D first T)
    (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (q : CutPlan F.stopLaws axes k)
    (o s : OperatingData completedHilbert)
    {u : Packets (finalCut F p o)} {A : CollisionData}
    (hp : F.particle = P.particle)
    (h : Calibrated u A (registeredFactors F p o) W start) :
    let x := finalCut F p o
    let y := stoppedCut F q s
    (SmallGraphLoss x.F.energy x.energyMap ∧ SmallGraphLoss x.F.energy x.energyMap.symm) ∧
      (SmallGraphLoss y.F.energy y.energyMap ∧ SmallGraphLoss y.F.energy y.energyMap.symm) := by
  intro x y
  obtain ⟨⟨u₁, u₂⟩, v₁, v₂⟩ := factors P F p o hp h
  have assigned : Assigned x (registeredFactors F p o) := (registerPair F p q o s).1.2.2
  have hmap := sharpReturn_energyMap_smallLoss assigned u₁ u₂ v₁ v₂
  exact ⟨hmap, hmap⟩

/-- One price for all incident dilations and both physical cuts,
at each strictly subcritical registered response order. -/
theorem scaled (P : Calibration c W start D first T) (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (q : CutPlan F.stopLaws axes k)
    (o s : OperatingData completedHilbert)
    {u : Packets (finalCut F p o)} {A : CollisionData}
    (hp : F.particle = P.particle)
    (h : Calibrated u A (registeredFactors F p o) W start)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 23/15) :
    let x := finalCut F p o
    let y := stoppedCut F q s
    ∃ C ≥ (0:ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ v z : completedHilbert.E,
      Graph (x.F.energy.power (23/15)) v z →
        x.D.energy.graphBound t (x.F.scaling L v) (C * ‖z‖) ∧
        y.D.energy.graphBound t (y.F.scaling L v) (C * ‖z‖) := by
  intro x y
  have hmap := (energyMap P F p q o s hp h).1.1
  obtain ⟨C, hC, hc⟩ := response_scaled_registered_graph (x := x) completedSectors rfl hmap ht ht'
  exact ⟨C, hC, fun {_} hL v z hz => ⟨hc hL v z hz, hc hL v z hz⟩⟩

end QG.Scalar.Integration.RegisteredCalibration
