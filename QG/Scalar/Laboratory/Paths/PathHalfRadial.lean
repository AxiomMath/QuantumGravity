import QG.Scalar.Integration.Placement.RegisteredRadialGraph
import QG.Scalar.Laboratory.Paths.PathHalfLow
import QG.Scalar.Scattering.RegisteredHomogeneous

/-! Pay the unshifted energy at the registered lower clock and on its complement. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson Witness QG.Approximation Scattering Scattering.RadialRegistration

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)

/-- On one positive low band the calibrated particle factor fixes the input.
Thus the homogeneous comparison applies there to the radial factor itself.
The graph of the same six clock factors pays the rest of the spectrum. -/
theorem pathHalfEnergy_radial {u : Packets (QG.Scalar.Integration.finalCut F p o)}
    {W : Canonical.RadialDelay.Windows} {a : ℝ}
    (h : Calibrated u A (QG.Scalar.Integration.registeredFactors F p o) W a)
    (R : Canonical.RadialProduct.Data u A (QG.Scalar.Integration.registeredFactors F p o))
    (ends : R.EndGraphBounds false) (hp : LowerClockPrescription R.low) :
    PathHalfEnergy (completedSectors.fock c.hbar).energy F.radial.map := by
  let x := QG.Scalar.Integration.finalCut F p o
  let f := QG.Scalar.Integration.registeredFactors F p o
  have ha : Assigned x f := (F.finalLaws.registeredAssignment p o f rfl rfl).1.2.2
  have hf : Canonical.FactorBounds f := F.controlsAt (cutPowerCore c) o p.registeredApproximation
  have hm : 0 < c.mass * R.M.B := R.low.shifts.small.1
  let d := min 1 (c.mass * R.M.B / 2)
  have hd : 0 < d := lt_min one_pos (half_pos hm)
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hd₂ : d < c.mass * R.M.B := (min_le_right _ _).trans_lt (half_lt_self hm)
  have shift := (QG.Scalar.Integration.registeredRadialProduct_power F p o R ends (by norm_num : 0 ≤ (1/2:ℝ))).1
  change PathHalfEnergy x.F.energy f.radial
  apply pathHalfEnergy_of_low (E := x.F.energy) (U := f.radial)
    (elementaryBoundary c).free.positive hd shift
  obtain ⟨K, hK, carry⟩ := (h.homogeneous ha hf R hp hd₁ hd₂).1 (1/2) (by norm_num)
  refine ⟨K, hK, ?_⟩
  intro v y hv hy
  have low : boundedEnergy x d v := hv
  have fixed : f.particle.symm v = v := (h.fixed v (Or.inr (Or.inl (boundedEnergy_mono hd₁ low)))).2
  have eq : x.energyMap v = f.radial v := by
    rw [ha.1]
    exact congrArg f.radial fixed
  rw [← eq]
  exact carry low hy

include p o in
/-- The chosen prescription and the full signed comparison on this registration provide all
radial hypotheses, including the end graph. -/
theorem pathHalfEnergy_selected_radial (S : Selection c A)
    {σ : ℝ} {T : ParticleCalibration.Table c}
    (cal : ParticleCalibration.Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower T)
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U) (hP : F.particle = cal.particle)
    (hR : F.radial = factor S.core b) :
    PathHalfEnergy (completedSectors.fock c.hbar).energy F.radial.map := by
  let ops := operating S.core o
  have h := calibrate cal F hP p ops
    (install S.core b S.ceilings S.separation S.deflection F hR p o)
  obtain ⟨R, _, _, _, ends, hp, _⟩ := S.registeredLowerGain b F hR p o
  exact pathHalfEnergy_radial F p ops h R (ends false) hp

end QG.Scalar.Laboratory
