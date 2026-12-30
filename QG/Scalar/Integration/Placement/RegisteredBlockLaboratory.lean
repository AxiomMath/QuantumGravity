import QG.Scalar.Integration.Placement.RegisteredBlockExchange
import QG.Scalar.Integration.Placement.RegisteredBlockGrowth
import QG.Scalar.Integration.Placement.RegisteredBlockOrders
import QG.Scalar.Measurements.Laboratory.MarkedLaboratory

/-! The original blocks pay the laboratory calendar. The fitted
prices and the opening are tested on the same extended placement. -/

noncomputable section
open Filter

namespace QG.Scalar.Integration.Marked.Opening

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields Scattering
open Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredEnergyOrigin (Probe Grants operating)
open RegisteredEmission (PolygonCopies)
open QG.Scalar.Geometry (CalibrationFit)
open QG.Scalar.Measurements.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (b : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (Q V₀ : FactorMap (elementaryBoundary c))
    {P₁ P₂ : ℕ → JointPrice} (lab : ElementaryPlan c P₁ P₂)
    (bins : ∀ j, lab.start ≤ j → Bins S.mesh j)
    {N : ℕ} {τ : ℝ}
    {sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table sched N}
    {O : RegisteredReserveInputs (.marked T)} (L : Opening O) (H : L.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)

local notation "V" => V₀.trans (lab.factor bins)
local notation "P" => calibratedPrincipal S cal b (Z.regular Q) V
local notation "F" => L.family H P
local notation "p" => Prod.fst (registeredPlans F m k)
local notation "q" => Prod.snd (registeredPlans F m k)
local notation "o" => operating S F ps G

/-- Installation and the two cut orders before any registered high
clock is supplied. The final cut order is the first field of Installed. -/
theorem blockLaboratory {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    (plan : Prepriced c V₀.map
      ((Z.regular Q).map.trans (RadialRegistration.factor S.core b).map) P₁ P₂)
    (late : LabFixes c (max 22 sched.C) N)
    {K Khead : ℝ} (hK : 17 ≤ K) (prices : TableBounds T K Khead)
    (copies : PolygonCopies L.generators (max 22 sched.C) N)
    (Zb : RegisteredClockBlocks) {R : ℝ} (place : Zb.LaboratoryPlacement V₀ lab bins R)
    (head : O.Q = Zb.Q (V).map) (hQ : JointOrders (base c).F Q.map)
    {B₀ K₀ : ℝ} (outer : RegisteredSplitting.OuterBands c B₀ K₀ Q.map) :
    RegisteredProductOrders F ∧ RegisteredCutOrders (D.stopped F q (o .stopped)) ∧
      lab.Installed (QG.Scalar.Measurements.Laboratory.registered D F p (o .final)) := by
  have hA := le_max_left (1 : ℝ) K₀
  obtain ⟨product, final, stopped⟩ :=
    L.blockOrders S cal b Z Q V H m k ps G D hK prices.depths prices.moving copies Zb
      place.carrier head place.band (place.strips N) place.radial hQ place.joint hA hA
      outer.affine outer.inverse.affine place.forward place.inverse
  have growth := L.blockGrowth H P hK prices copies Zb place.carrier head
  let r₀ := QG.Scalar.Measurements.Laboratory.registered D F p (o .final)
  let A₀ := (Z.regular Q).map.trans (RadialRegistration.factor S.core b).map
  refine ⟨product, stopped, final, plan lab r₀ (lab.motion bins) (lab.motion_swap bins)
    rfl rfl growth.1 growth.2.1,
    lab.motion_fit bins r₀ V₀.map A₀ rfl rfl (.of_forall place.leave)
      (selected_cells S b Z Q outer), ?_⟩
  filter_upwards [eventually_ge_atTop lab.start] with j hj
  have fixed := late L H P (place.carrier.hard head) copies.tuples
    (lab.ready j hj).1.1 (lab.tests hj).1
  exact ⟨fun v => (fixed v).1, fun v => (fixed v).2.1, fun v => (fixed v).2.2.1,
    fun v => (fixed v).2.2.2⟩

end QG.Scalar.Integration.Marked.Opening
