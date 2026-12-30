import QG.Scalar.Integration.Experiments.RegisteredLaboratoryProbe
import QG.Scalar.Integration.Splitting.RegisteredOuterGraphs
import QG.Scalar.Dynamics.Einstein.RestrictedPairs
import QG.Scalar.Dynamics.Einstein.MarkedWords.PhysicalPrice

/-! `sp:II:price-conditions`. The two insertions on the actual registered laboratory,
before and after the occupied change. The clock and emission changes enter after this step.
-/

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
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {R : ShiftRows c}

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
    (hr : R.Enclosed)
    (priced : ∀ sign : Bool, R.PricedBlock (fun _ =>
      if sign then (Z.regular Q).map else (Z.regular Q).map.symm))

include hI bands particle hr priced

/-- The only probe bound needed here is at the short probe time.
The two nontrivial changes use the same confined windows as their
inverse actions. -/
theorem pairs_before_opening (X : FactorMap (elementaryBoundary c))
    (off : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) → V.map v = v)
    (forward : ∀ t, 0 < t → PowerOrderOn (base c).F.energy V.map univ t t)
    (reverse : ∀ t η, 0 < t → 0 < η →
      PowerOrderOn (base c).F.energy V.map.symm univ (t+η) t)
    (placed : ∀ U ∈ [(QG.Scalar.Binding.PrivateBinding.bind T).map, X.map],
      let Y : Unitary completedHilbert completedHilbert := (V.map.symm.trans U).trans V.map
      R.Confined (unitaryOp Y - 1) ∧ R.Confined (unitaryOp Y.symm - 1))
    (probe : ∀ (z : Label) (q : ℝ), 0 < q → UniformOrder (base c).F.energy (fun L =>
      (V.map.symm.trans ((lateShear c).W completedSectors whiteBasis
        (responseProbe L (amplitude c.hbar z)))).trans V.map) q) :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend (QG.Scalar.Binding.PrivateBinding.bind T) I X I
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    ∀ s, FixedList s → ResponseCorePairs (D.field F p o) s := by
  intro P F p o
  have kick : R.KickPlacement F := .of_orders off forward reverse
  have banks : ∀ U ∈ [F.emission.map, F.occupied.map, F.clockRotation.map, F.binding.map],
      let Y : Unitary completedHilbert completedHilbert := (V.map.symm.trans U).trans V.map
      R.Confined (unitaryOp Y - 1) ∧ R.Confined (unitaryOp Y.symm - 1) := by
    intro U hU
    change U ∈ [I.map, X.map, I.map, (QG.Scalar.Binding.PrivateBinding.bind T).map] at hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl | rfl
    · exact confined_identity R V I hI
    · exact placed X.map (by simp)
    · exact confined_identity R V I hI
    · exact placed _ (List.mem_cons_self)
  let radial := rareReturnRegisteredRadial S rad F rfl p o
  have ends := rareReturn_registered_radial_lowerGain S rad F rfl p o
  have regular := Z.regularPowers Q (le_max_left 1 K) (le_max_left 1 K)
    bands.affine bands.inverse.affine
  have pairs := ShiftRows.registered_core_pairs_of_orders (Fields.field F.finalLaws p o)
    hr kick banks ⟨priced true, priced false⟩ (fun j hj => regular j hj.le)
    (fun j hj => particle j hj.le) radial
    (fun j hj => registeredRadialProduct_power F p o radial (ends.1 false) hj.le) probe
  exact fun s hs => (pairs s hs).restrict D.positive D.chart (Fields.field F.finalLaws p o)

/-- The measured laboratory requires no impulse estimate from the
original clock placement. Its exchange preserves each graph in both
directions and its three late changes are identities. -/
theorem laboratory_pairs
    {P₁ P₂ : ℕ → JointPrice} (lab : ElementaryPlan c P₁ P₂)
    (bins : ∀ j, lab.start ≤ j → Bins S.mesh j)
    (place : V.map = (lab.factor bins).map)
    (off : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) →
      (lab.factor bins).map v = v)
    (binding : let W := (lab.factor bins).map
      let Y : Unitary completedHilbert completedHilbert := (W.symm.trans (QG.Scalar.Binding.PrivateBinding.bind T).map).trans W
      R.Confined (unitaryOp Y - 1) ∧ R.Confined (unitaryOp Y.symm - 1)) :
    let P := calibratedPrincipal S cal rad (Z.regular Q) V
    let F := P.extend (QG.Scalar.Binding.PrivateBinding.bind T) I I I
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    ∀ s, FixedList s → ResponseCorePairs (D.field F p o) s := by
  refine pairs_before_opening S cal rad Z Q V I T m k ps G D hI bands particle hr priced I
    ?_ ?_ (laboratory_reverse V lab bins place) ?_ ?_
  · rwa [place]
  · rw [place]
    exact fun t ht => ((lab.motion_swap bins).powers t ht.le).1
  · intro U hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl
    · rw [place]
      exact binding
    · exact confined_identity R V I hI
  · rw [place]
    exact laboratory_probes lab bins

end QG.Scalar.Integration.Marked
