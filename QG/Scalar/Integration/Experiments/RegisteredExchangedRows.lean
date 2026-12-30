import QG.Scalar.Integration.Experiments.RegisteredLaboratoryPairs
import QG.Scalar.Integration.Experiments.RegisteredLaboratoryShift

noncomputable section

open Set

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields
open Canonical.BodyPlacement (Supported)
open QG.Scalar.Dynamics.Radiation QG.Scalar.Measurements.Laboratory
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000

set_option backward.isDefEq.respectTransparency false in
/-- The same marked exchange supplies the shifted propagation and the two
insertions, with the placement, confinement and probe orders used by the insertions. -/
theorem exchanged_rows {c : Constants} {collision : CollisionData}
    (S : RadialRegistration.Selection c collision)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (rad : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V I : FactorMap (elementaryBoundary c))
    {N : ℕ} {τ : ℝ} {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (base c) QG.Scalar.Binding.radiusCalibration τ}
    (T : QG.Scalar.Binding.PrivateBinding.Table sched N)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)
    {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    (hI : I.map = LinearIsometryEquiv.refl ℂ completedHilbert.E)
    {edge K : ℝ} (bands : RegisteredSplitting.OuterBands c edge K Q.map)
    (particle : ∀ p ≥ (0 : ℝ), PowerOrderOn (base c).F.energy cal.particle.map univ p p ∧
      PowerOrderOn (base c).F.energy cal.particle.map.symm univ p p)
    (motion : ∀ sign : Bool, ShiftShellMotion c (fun _ _ =>
      if sign then (Z.regular Q).map else (Z.regular Q).map.symm))
    (R : ShiftRows c) (hR : R.Enclosed)
    (priced : ∀ sign : Bool, R.PricedBlock (fun _ =>
      if sign then (Z.regular Q).map else (Z.regular Q).map.symm))
    {P₁ P₂ : ℕ → JointPrice} (lab : ElementaryPlan c P₁ P₂)
    (bins : ∀ j, lab.start ≤ j → Bins S.mesh j)
    (placed : V.map = (lab.factor bins).map)
    (off : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) →
      (lab.factor bins).map v = v)
    (both : R.Both (lab.factor bins).map (QG.Scalar.Binding.PrivateBinding.bind T).map)
    (confined : let W := (lab.factor bins).map
      let Y : Unitary completedHilbert completedHilbert :=
        (W.symm.trans (QG.Scalar.Binding.PrivateBinding.bind T).map).trans W
      R.Confined (unitaryOp Y - 1) ∧ R.Confined (unitaryOp Y.symm - 1)) :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend (QG.Scalar.Binding.PrivateBinding.bind T) I I I
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    PhysicalShift (D.field F p o) ∧
    (∀ s, FixedList s → ResponseCorePairs (D.field F p o) s) ∧
    R.KickPlacement F ∧
    (∀ X ∈ [F.emission.map, F.occupied.map, F.clockRotation.map, F.binding.map],
      let Y : Unitary completedHilbert completedHilbert := (V.map.symm.trans X).trans V.map
      R.Confined (unitaryOp Y - 1) ∧ R.Confined (unitaryOp Y.symm - 1)) ∧
    (∀ (z : Label) (q : ℝ), 0 < q → UniformOrder (base c).F.energy (fun L =>
      (V.map.symm.trans ((lateShear c).W completedSectors whiteBasis
        (responseProbe L (amplitude c.hbar z)))).trans V.map) q) := by
  intro P F p o
  refine ⟨?_, laboratory_pairs S cal rad Z Q V I T m k ps G D hI bands particle hR priced
    lab bins placed off confined, ?_, ?_, ?_⟩
  · exact laboratory_shift S cal rad Z Q V I T m k ps G D hI bands particle motion hR
      lab bins placed off both
  · refine ShiftRows.KickPlacement.of_orders ?_ ?_ (laboratory_reverse V lab bins placed)
    · rwa [show F.placement.map = V.map from rfl, placed]
    · rw [show F.placement.map = V.map from rfl, placed]
      exact fun t ht => ((lab.motion_swap bins).powers t ht.le).1
  · intro X hX
    change X ∈ [I.map, I.map, I.map, (QG.Scalar.Binding.PrivateBinding.bind T).map] at hX
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
    have identity := confined_identity R V I hI
    rcases hX with rfl | rfl | rfl | rfl
    · exact identity
    · exact identity
    · exact identity
    · rw [placed]
      exact confined
  · rw [placed]
    exact laboratory_probes lab bins

end QG.Scalar.Integration.Marked
