import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedCentre
import QG.Scalar.Dynamics.Einstein.Transport.OrbitSoftFlight
import QG.Scalar.Dynamics.Einstein.MovingFrames.SoftSelected
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadClock

/-! The broad time band at a vanishing endpoint of the orbit. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Witness Boson Fields QG.Approximation Radiation
open Scattering Scattering.ParticleCalibration
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

/-- The soft broad time-insertion price at time one. -/
def SoftOrbitBand {c : Constants} {x : Realized c} (f : Factors x) (S : Sectors x.H)
    (stage : ℝ → ℕ) : Prop :=
  ∃ ε > (0 : ℝ), ∀ M : ℕ → ℝ, (∀ m, 0 ≤ M m) →
    ∃ k : ℕ, ∀ᶠ l : ℝ in atTop, ∀ {y : Amp}, SmoothEnergy y →
      (∀ m, xNorm m y ≤ M m) → Amplitude (toAmp c y) →
      xNorm 1 y ^ 2 * (1 + (stage (l ^ 5) : ℝ)) ≤ ε →
      BroadTimeBand f S l 1 y y ((normAmp y)^2) k

section Selected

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
theorem soft_orbit_factors
    (binding clock occupied emission : FactorMap (elementaryBoundary c))
    (Q V : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants) :
    let P := QG.Scalar.Integration.calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend binding clock occupied emission
    let plans := QG.Scalar.Integration.registeredPlans F m k
    let o := operating S F ps G .final
    let x := D.final F plans.1 o
    let f : Factors x := D.factors F plans.1 o
    SoftOrbitBand f completedSectors S.design.windows.stage ∧
      SoftOrbitFlight f completedSectors S.design.windows.stage := by
  intro P F plans o x f
  let R := rareReturnRegisteredRadial S rad F rfl plans.1 o
  have hCal := QG.Scalar.Integration.RegisteredOpeningColumns.calibratedAt S cal rad F plans.1 plans.2 ps G rfl rfl
  have hGain := rareReturn_registered_radial_lowerGain S rad F rfl plans.1 o
  obtain ⟨d, hd, hForward, hReverse⟩ :=
    closingList_registered_radial_homogeneous hCal.core hCal.generator R hGain.2.1
  have hBounds : Canonical.FactorBounds f :=
    F.controlsAt (cutPowerCore c) o plans.1.registeredApproximation
  have low (loss : ℝ) (hl : 0 < loss) (hu : loss < 1) (j : ℕ) :
      AppliedLowerGain R completedSectors loss 0 j :=
    hGain.2.2 (loss := loss) hl hu 0 j
  have upper := rareReturn_registered_upperInsertionGain S rad F rfl plans.1 o
  have orders (j : ℕ) := QG.Scalar.Integration.registeredRadialProduct_power F plans.1 (RadialRegistration.operating S.core o)
    R (hGain.1 false) (Nat.cast_nonneg j)
  have control := (hBounds f.radial (by simp)).1
  obtain ⟨εBand, hεBand, hBand⟩ :=
    softBroadClock R completedSectors rfl control low upper hd hForward hReverse orders
  have joint : QG.Scalar.Integration.JointOrders x.F f.radial := ⟨hCal.powers,hCal.inverse⟩
  refine ⟨⟨εBand, hεBand, fun ceiling hCeiling => ?_⟩,
    soft_orbit_flight R completedSectors rfl control low upper hd hForward hReverse orders joint⟩
  obtain ⟨i, hi⟩ := (hBand ceiling hCeiling).1
  exact ⟨i, hi.mono fun _ hn => hn 1 one_ne_zero⟩

set_option backward.isDefEq.respectTransparency false in
/-- The selected slab supplies the soft time band and moving clock on its installed radial product. -/
theorem soft_orbit_selected {N : ℕ} {τ : ℝ}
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
    let f : Factors x := D.factors F plans.1 o
    SoftOrbitBand f completedSectors S.design.windows.stage ∧
      SoftOrbitFlight f completedSectors S.design.windows.stage := by
  intro P F plans o x f
  exact soft_orbit_factors D S cal rad Z F.binding F.clockRotation F.occupied F.emission Q V m k ps G

set_option backward.isDefEq.respectTransparency false in
/-- The selected slab supplies the soft time band on its installed radial product. -/
theorem soft_orbit_band_selected {N : ℕ} {τ : ℝ}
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
    let f : Factors x := D.factors F plans.1 o
    SoftOrbitBand f completedSectors S.design.windows.stage :=
  (soft_orbit_selected D S cal rad Z M H Q V m k ps G).1

end Selected

/-- At a vanishing fitted point the centre itself supplies the gradient,
and its squared amplitude norm supplies the scalar time reading. -/
theorem SoftOrbitBand.vanishing {c : Constants} {x : Realized c} {f : Factors x} {S : Sectors x.H}
    {stage : ℝ → ℕ} {L a : ℕ → ℝ} {p : ℕ → Amp} (h : SoftOrbitBand f S stage)
    (hL : Tendsto L atTop atTop) (hp : FittedCentre c L p)
    (hVanishing : ∀ m, Tendsto (fun n => xNorm m (p n)) atTop (𝓝 0))
    (hStage : Tendsto (fun n => xNorm 1 (p n) ^ 2 * (1 + (stage ((L n) ^ 5) : ℝ))) atTop (𝓝 0))
    (ha : Tendsto a atTop (𝓝 0)) :
    (∀ᶠ n in atTop, X 2 (p n)) ∧ subpower atTop L (fun n => xNorm 2 (p n)) 0 ∧
    (∃ k, ∀ᶠ n in atTop, BroadTimeBand f S (L n) 1 (p n) (p n) ((normAmp (p n))^2) k) ∧
    Tendsto (fun n => (normAmp (p n))^2 - a n) atTop (𝓝 0) := by
  choose M hM using fun m => (hVanishing m).bddAbove_range
  have hCeiling (n m : ℕ) : xNorm m (p n) ≤ M m := hM m (mem_range_self n)
  have hNonneg (m : ℕ) : 0 ≤ M m := (Real.sqrt_nonneg _).trans (hCeiling 0 m)
  obtain ⟨ε, hε, hPrice⟩ := h
  obtain ⟨k, hk⟩ := hPrice M hNonneg
  refine ⟨.of_forall fun n => hp.smooth n 2, ?_, ⟨k, ?_⟩, ?_⟩
  · intro ξ hξ
    filter_upwards [hp.size 2 ξ hξ] with n hn
    rw [abs_of_nonneg (show 0 ≤ xNorm 2 (p n) from Real.sqrt_nonneg _)]
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans ((le_abs_self _).trans hn)
  · filter_upwards [hL.eventually hk, hStage.eventually_le_const hε] with n hn hSmall
    exact hn (hp.smooth n) (hCeiling n) (hp.valid n) hSmall
  · have hNorm : Tendsto (fun n => normAmp (p n)) atTop (𝓝 0) := by
      simpa only [xNorm_zero_eq_normAmp] using hVanishing 0
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] using (hNorm.pow 2).sub ha

end QG.Scalar.Dynamics.Einstein
