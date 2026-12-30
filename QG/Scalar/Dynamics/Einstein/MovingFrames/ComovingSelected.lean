import QG.Scalar.Dynamics.Einstein.MovingFrames.ComovingInstalled
import QG.Scalar.Dynamics.Einstein.Rotations.TinySelected
import QG.Scalar.Dynamics.Radiation.Counting.ClosingListRareRegistered

/-! Both normalized graph estimates on the same radial product, colour
flows, carrier and marked opening as in the relative measurement. -/

noncomputable section
open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Einstein
open ScalarModel ScalarModel.BH Witness Boson Fields QG.Approximation
open Scattering Scattering.ParticleCalibration
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {c : Constants} {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {A : CollisionData} (S : RadialRegistration.Selection c A)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
      (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (rad : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : QG.Scalar.Integration.RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)

set_option backward.isDefEq.respectTransparency false in
theorem comoving_factors_both
    (binding clock occupied emission : FactorMap (elementaryBoundary c))
    (Q V : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants) :
    let P := QG.Scalar.Integration.calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend binding clock occupied emission
    let plans := QG.Scalar.Integration.registeredPlans F m k
    let o := operating S F ps G .final
    let x := D.final F plans.1 o
    let f := D.factors F plans.1 o
    NewtonLowSquare f completedSectors (Barriers.threshold c (D.e.bound * D.e.small)) →
    (∀ {t : ℝ}, 1 ≤ t → ∀ v : completedHilbert.E,
      (∀ n, ∀ᵐ q ∂volume, completedSectors.wave n v q ≠ 0 →
        (freeTotal c.hbar q).1 ≤ c.mass*t ∧ ∀ i, frequency c (q i) < (t^4)⁻¹) →
      Q.map v = v) →
    ComovingPrice x x.J ∧ ComovingPrice x x.J.symm ∧ ComovingWaits x := by
  intro P F plans o x f hLow hOuter
  have hCal := QG.Scalar.Integration.RegisteredOpeningColumns.calibratedAt S cal rad F plans.1 plans.2 ps G rfl rfl
  let R := rareReturnRegisteredRadial S rad F rfl plans.1 o
  have hGain := rareReturn_registered_radial_lowerGain S rad F rfl plans.1 o
  obtain ⟨d, hd, hV, hV'⟩ :=
    Radiation.closingList_registered_radial_homogeneous hCal.core hCal.generator R hGain.2.1
  have hParticle (v : x.H.E) (hv : boundedEnergy x 1 v) : f.particle v = v :=
    (hCal.fixed v (Or.inr (Or.inl hv))).1
  have hAssigned : Assigned x f :=
    (F.finalLaws.registeredAssignment plans.1 o (QG.Scalar.Integration.registeredFactors F plans.1 o) rfl rfl).1.2.2
  have hBounds : Canonical.FactorBounds f :=
    F.controlsAt (cutPowerCore c) o plans.1.registeredApproximation
  have hQ := Radiation.rareReturn_outgoing_outer_fixes_low_energy (x := x) completedSectors rfl
    Q.map hOuter (half_lt_self (planck_pos c))
  obtain ⟨hq,hq'⟩ := comovingPrice_fixed (x := x) completedSectors rfl Q.map
    (half_pos (planck_pos c)) hQ ⟨Q.forward,Q.backward⟩
  obtain ⟨hz,hz'⟩ := comovingPrice_rotation (x := x) cube (QG.Scalar.Integration.RegisteredSplitting.ramp c)
    (QG.Scalar.Integration.RegisteredSplitting.profile_spec c).1 (QG.Scalar.Integration.RegisteredSplitting.profile_edges c).1
    (QG.Scalar.Integration.RegisteredSplitting.profile_edges c).2 Z.window Z.start Z.scheduled.cap_bound
    completedSectors rfl Z.inner.map Z.rotation
  refine comoving_installed_both completedSectors rfl hAssigned hBounds
    (Barriers.threshold_pos c _) hLow hParticle ?_ hd hV hV'
  rw [show f.regular = Z.inner.map.trans Q.map from rfl, LinearIsometryEquiv.symm_trans]
  exact ⟨hz.trans hq,hq'.trans hz'⟩

set_option backward.isDefEq.respectTransparency false in
theorem comoving_selected_both {N : ℕ} {τ : ℝ}
    {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table sched N} {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)}
    (M : QG.Scalar.Integration.Marked.Opening O) (H : M.Bounds)
    (Q V : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants) :
    let P := QG.Scalar.Integration.calibratedPrincipal S cal rad (Z.regular Q) V
    let F := M.family H P
    let plans := QG.Scalar.Integration.registeredPlans F m k
    let o := operating S F ps G .final
    let x := D.final F plans.1 o
    let f := D.factors F plans.1 o
    NewtonLowSquare f completedSectors (Barriers.threshold c (D.e.bound * D.e.small)) →
    (∀ {t : ℝ}, 1 ≤ t → ∀ v : completedHilbert.E,
      (∀ n, ∀ᵐ q ∂volume, completedSectors.wave n v q ≠ 0 →
        (freeTotal c.hbar q).1 ≤ c.mass*t ∧ ∀ i, frequency c (q i) < (t^4)⁻¹) →
      Q.map v = v) →
    ComovingPrice x x.J ∧ ComovingPrice x x.J.symm ∧ ComovingWaits x := by
  intro P F plans o x f hLow hOuter
  exact comoving_factors_both D S cal rad Z F.binding F.clockRotation F.occupied F.emission
    Q V m k ps G hLow hOuter

set_option backward.isDefEq.respectTransparency false in
theorem comoving_selected {N : ℕ} {τ : ℝ}
    {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table sched N} {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)}
    (M : QG.Scalar.Integration.Marked.Opening O) (H : M.Bounds)
    (Q V : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants) :
    let P := QG.Scalar.Integration.calibratedPrincipal S cal rad (Z.regular Q) V
    let F := M.family H P
    let plans := QG.Scalar.Integration.registeredPlans F m k
    let o := operating S F ps G .final
    let x := D.final F plans.1 o
    let f := D.factors F plans.1 o
    NewtonLowSquare f completedSectors (Barriers.threshold c (D.e.bound * D.e.small)) →
    (∀ {t : ℝ}, 1 ≤ t → ∀ v : completedHilbert.E,
      (∀ n, ∀ᵐ q ∂volume, completedSectors.wave n v q ≠ 0 →
        (freeTotal c.hbar q).1 ≤ c.mass*t ∧ ∀ i, frequency c (q i) < (t^4)⁻¹) →
      Q.map v = v) →
    ComovingPrice x x.J.symm ∧ ComovingWaits x := by
  intro P F plans o x f hLow hOuter
  exact (comoving_selected_both D S cal rad Z M H Q V m k ps G hLow hOuter).2

end QG.Scalar.Dynamics.Einstein
