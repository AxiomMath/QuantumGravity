import QG.Scalar.Integration.Placement.RegisteredOccupiedShell
import QG.Scalar.Integration.Propagation.RegisteredImpulsePrincipal
import QG.Scalar.Integration.Placement.RegisteredOrderedSelection
import QG.Scalar.Integration.Experiments.RegisteredLaboratoryRows
import QG.Scalar.Integration.Splitting.RegisteredOuterGraphs
import QG.Scalar.Dynamics.Radiation.SharpBindingShift

/-! Shifted propagation through the actual laboratory exchange and
binding. The two laboratory faces preserve every ordinary energy
order. The incident increase therefore comes only from the binding. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.Marked

open ScalarModel ScalarModel.BH Witness Boson Recognition QG.Approximation Fields QG.Spectral
open Canonical.BodyPlacement (Supported)
open QG.Scalar.Dynamics.Radiation QG.Scalar.Dynamics.Radiation.ShiftRows
open QG.Scalar.Measurements.Laboratory
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private physical_of_impulse from QG.Scalar.Dynamics.Radiation.Shifts.ShiftWord
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {R : ShiftRows c}

private theorem shift_identity (R : ShiftRows c)
    (P : Unitary completedHilbert completedHilbert) :
    R.Both P (LinearIsometryEquiv.refl ℂ completedHilbert.E) := by
  let I := LinearIsometryEquiv.refl ℂ completedHilbert.E
  have h : (P.symm.trans I).trans P = I :=
    LinearIsometryEquiv.ext fun v => P.apply_symm_apply v
  have eq : (P.symm.trans I.symm).trans P = I := h
  change R.Letter (fun _ _ => (P.symm.trans I).trans P) ∧
    R.Letter (fun _ _ => (P.symm.trans I.symm).trans P)
  rw [h, eq]
  exact ⟨Letter.block (ShiftBlock.refl R), Letter.block (ShiftBlock.refl R)⟩

private theorem shifted_annular {g : Amp} (hg : Annular g) :
    ShiftNormalPower (base c) (fun L t =>
      (lateShear c).W completedSectors whiteBasis (dilate L ((L*t) • g))) := by
  intro k _ ζ hζ
  obtain ⟨K, hK, shift⟩ := shifted_impulse (lateShear c) completedSectors hg
    (q := k) (K := 1) (M := 1) (Nat.cast_nonneg k) hζ zero_le_one zero_le_one
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  intro t ht u y hy
  let E := (completedSectors.fock c.hbar).energy
  have graph := (impulseShiftedEnergy_graph E (L*t^2) k u y).mp hy
  obtain ⟨out, hOut, price⟩ := shift (b := t) (t := t) hL ht (by rw [one_mul]) whiteBasis graph
  exact ⟨out, (impulseShiftedEnergy_graph E (L*t^2) k _ out).mpr hOut, price⟩

/-- Use the physical shifted bound for the shear between the two
exact-order exchange estimates. The low faces include both ends of
the exchange, for every incident annular amplitude. -/
theorem laboratory_impulse (hr : R.Enclosed)
    {P₁ P₂ : ℕ → JointPrice} (lab : ElementaryPlan c P₁ P₂)
    {mesh : Canonical.RadialDelay.UpperMesh} (bins : ∀ j, lab.start ≤ j → Bins mesh j)
    (off : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) →
      (lab.factor bins).map v = v) {g : Amp} (hg : Annular g) :
    let V := (lab.factor bins).map
    R.Letter (fun L t => (V.symm.trans ((lateShear c).W completedSectors whiteBasis
      (dilate L ((L*t) • g)))).trans V) := by
  intro V
  let X (L t : ℝ) := (lateShear c).W completedSectors whiteBasis (dilate L ((L*t) • g))
  have orders := (lab.motion_swap bins).powers
  have forward : ShiftNormalPower (base c) (fun _ _ => V) :=
    .of_power (fun k _ => (orders k (Nat.cast_nonneg k)).1)
  have reverse : ShiftNormalPower (base c) (fun _ _ => V.symm) :=
    .of_power (fun k _ => (orders k (Nat.cast_nonneg k)).2)
  have pulse : ShiftNormalPower (base c) X := shifted_annular hg
  have enter : R.OnShell (fun _ _ => V.symm) :=
    OnShell.placement hr (fun v hv => V.symm_apply_eq.mpr (off v hv).symm)
  have leave : R.OnShell (fun _ _ => V) := OnShell.placement hr off
  have step : R.OnShell X := (ShiftShellMotion.impulse (lateShear c) whiteBasis hg).onShell
  exact Letter.block ⟨((reverse.trans pulse).trans forward).cost, (enter.trans step).trans leave⟩

variable {collision : CollisionData} (S : RadialRegistration.Selection c collision)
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

variable (hI : I.map = LinearIsometryEquiv.refl ℂ completedHilbert.E)
    {edge K : ℝ} (bands : RegisteredSplitting.OuterBands c edge K Q.map)
    (particle : ∀ p ≥ (0:ℝ), PowerOrderOn (base c).F.energy cal.particle.map univ p p ∧
      PowerOrderOn (base c).F.energy cal.particle.map.symm univ p p)
    (motion : ∀ t : Bool, ShiftShellMotion c (fun _ _ =>
      if t then (Z.regular Q).map else (Z.regular Q).map.symm))

variable (hr : R.Enclosed)
include hI bands particle motion hr

set_option backward.isDefEq.respectTransparency false in
private theorem shift_before_opening (X : FactorMap (elementaryBoundary c))
    (binding : R.Both V.map (QG.Scalar.Binding.PrivateBinding.bind T).map)
    (occupied : R.Both V.map X.map)
    (pulse : ∀ z : Label, Annular (amplitude c.hbar z) →
      R.Letter (fun L t => (V.map.symm.trans ((lateShear c).W completedSectors whiteBasis
        (dilate L ((L*t) • amplitude c.hbar z)))).trans V.map)) :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend (QG.Scalar.Binding.PrivateBinding.bind T) I X I
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    PhysicalShift (D.field F p o) := by
  intro P F p o
  let radial := rareReturnRegisteredRadial S rad F rfl p o
  have gain := rareReturn_registered_radial_lowerGain S rad F rfl p o
  have regular := Z.regularPowers Q (le_max_left 1 K) (le_max_left 1 K)
    bands.affine bands.inverse.affine
  have banks : ∀ Y ∈ [F.emission.map, F.occupied.map, F.clockRotation.map, F.binding.map],
      R.Both F.placement.map Y := by
    have id : R.Both V.map I.map := hI.symm ▸ shift_identity R V.map
    intro Y hY
    change Y ∈ [I.map, X.map, I.map, (QG.Scalar.Binding.PrivateBinding.bind T).map] at hY
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hY
    rcases hY with rfl | rfl | rfl | rfl
    · exact id
    · exact occupied
    · exact id
    · exact binding
  intro d hd
  exact physical_of_impulse hr F p o radial
    (fun _ hp => registeredRadialProduct_power F p o radial (gain.1 false) hp.le)
    (fun j hj => regular j hj.le) (fun j hj => particle j hj.le) motion banks pulse
    (Fields.field F.finalLaws p o) (d := d) hd

set_option backward.isDefEq.respectTransparency false in
/-- All ordered impulses and waits of a closing list on the registered
laboratory, before any clock opening. -/
theorem laboratory_shift
    {P₁ P₂ : ℕ → JointPrice} (lab : ElementaryPlan c P₁ P₂)
    (bins : ∀ j, lab.start ≤ j → Bins S.mesh j)
    (place : V.map = (lab.factor bins).map)
    (off : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) →
      (lab.factor bins).map v = v)
    (binding : R.Both (lab.factor bins).map (QG.Scalar.Binding.PrivateBinding.bind T).map) :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend (QG.Scalar.Binding.PrivateBinding.bind T) I I I
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    PhysicalShift (D.field F p o) := by
  intro P F p o
  have pair : R.Both V.map (QG.Scalar.Binding.PrivateBinding.bind T).map := by rwa [place]
  have id : R.Both V.map I.map := hI.symm ▸ shift_identity R V.map
  intro d hd
  refine shift_before_opening S cal rad Z Q V I T m k ps G D hI bands particle motion hr
    I pair id ?_ (d := d) hd
  intro z hz
  rw [place]
  exact laboratory_impulse hr lab bins off hz

set_option backward.isDefEq.respectTransparency false in
/-- The occupied field needs only the original impulse estimate.
The exchange, regular maps and particle calibration are paid here. -/
theorem stopped_shift (O : RegisteredReserveInputs (.marked T))
    (V₀ : FactorMap (elementaryBoundary c)) (hB : 0 < edge)
    {P₁ P₂ : ℕ → JointPrice} (lab : ElementaryPlan c P₁ P₂)
    (bins : ∀ j, lab.start ≤ j → Bins S.mesh j)
    (place : V = V₀.trans (lab.factor bins))
    (off : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) → V.map v = v)
    (banks : R.Both V.map (QG.Scalar.Binding.PrivateBinding.bind T).map ∧ R.Both V.map O.occupied.map)
    (impulses : PrincipalImpulses c V₀.map (lateShear c) whiteBasis) :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend (QG.Scalar.Binding.PrivateBinding.bind T) I O.occupied I
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    PhysicalShift (D.field F p o) := by
  intro P F p o
  have calibrated := RegisteredOpeningColumns.calibratedAt S cal rad F p
    (registeredPlans F m k).2 ps G rfl rfl
  have regular := Z.regularPowers Q (le_max_left 1 K) (le_max_left 1 K)
    bands.affine bands.inverse.affine
  intro d hd
  refine shift_before_opening S cal rad Z Q V I T m k ps G D hI bands particle motion hr
    O.occupied banks.1 banks.2 ?_ (d := d) hd
  refine hr.impulse V.map (Z.regular Q).map cal.particle.map (lateShear c) whiteBasis
    off (fun j hj => regular j hj.le) (fun j hj => particle j hj.le) ?_
  rw [place]
  intro z hz
  exact RegisteredImpulse.principal lab bins Z Q cal.particle V₀ hB bands
    (fun v hv => (calibrated.fixed v (Or.inr (Or.inl hv))).1) particle
    (X := fun L t => (lateShear c).W completedSectors whiteBasis
      (dilate L ((L*t) • amplitude c.hbar z))) (impulses z hz)

end QG.Scalar.Integration.Marked
