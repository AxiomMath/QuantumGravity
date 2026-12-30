import QG.Scalar.Integration.Experiments.RegisteredMarkedSelection
import QG.Scalar.Integration.Experiments.RegisteredMarkedProducts
import QG.Scalar.Integration.Experiments.RegisteredTableBounds

/-! The marked head at the physical radial fit before the high clock
is installed. The two strips enter at their original depth. -/

noncomputable section
open Set

namespace QG.Scalar.Integration.Marked.Opening

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields
open QG.Scalar.Geometry (CalibrationFit)
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredEnergyOrigin (Probe Grants operating)
open RegisteredHead (OnStrips Rows Mixed fieldPrefix)

set_option autoImplicit false
set_option maxHeartbeats 1800000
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
    (Q V : FactorMap (elementaryBoundary c))
    {N : ℕ} {τ : ℝ}
    {W : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table W N}
    {O : RegisteredReserveInputs (.marked T)} (L : Marked.Opening O) (H : L.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)

local notation "P" => calibratedPrincipal S cal b (Z.regular Q) V
local notation "F" => L.family H P
local notation "p" => Prod.fst (registeredPlans F m k)
local notation "q" => Prod.snd (registeredPlans F m k)
local notation "o" => operating S F ps G
local notation "π₀" => completedSectors.fock c.hbar

/-- The two calibrated factors and both strip identities suffice
for the chronological split and the critical fixed-copy estimate. -/
theorem calibrated_head {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    (strips : OnStrips (base c) N V.map)
    (regular_strips : OnStrips (base c) N (Z.regular Q).map)
    {K Khead : ℝ} (hKhead : 1 ≤ Khead) (prices : TableBounds T K Khead) :
    ∀ (l : ℝ), 1 ≤ l → ∀ v y : completedHilbert.E,
      Graph ((π₀).energy.power (23/15)) v y →
      let u : completedHilbert.E := completedSectors.scaling l v
      let a : completedHilbert.E := (F).binding.map.symm ((fieldPrefix F).symm u)
      let fixedHead : completedHilbert.E := T.fixed.fixed a
      let rest : completedHilbert.E :=
        (F).emission.map.symm ((F).occupied.map.symm ((F).clockRotation.map (a - fixedHead)))
      (D.final F p (o .final)).J.symm u = fixedHead + rest ∧
        Mixed c fixedHead (4*Khead*(4/c.mass)^(23/15 : ℝ)*‖y‖) := by
  have calibrated := RegisteredOpeningColumns.calibratedAt S cal b F p q ps G rfl rfl
  obtain ⟨R, _⟩ := calibrated.radial
  have prefixStrips : OnStrips (base c) N (fieldPrefix F) :=
    RegisteredHead.calibrated_strips cal strips regular_strips
  intro l hl v y hy
  exact L.restrictedHead H P p (o .final) D.positive D.chart strips regular_strips R
    prefixStrips hKhead prices.rows hl hy

end QG.Scalar.Integration.Marked.Opening
