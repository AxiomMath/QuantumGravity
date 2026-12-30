import QG.Scalar.Dynamics.Einstein.MarkedWords.BankSynthesis
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedLate
import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkedFixed
import QG.Scalar.Dynamics.Einstein.RegisteredInverse
import QG.Scalar.Dynamics.Einstein.MovingFrames.SoftSelected
import QG.Scalar.Integration.Experiments.RegisteredMarkedSelection

/-! The spectral inverse on the very same marked installation as the
Einstein tests. One floor covers the fixed table, emission bank and
complementary shifts, before either operating plan is chosen. -/

noncomputable section
open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Integration.RegisteredClockBlocks (ofClock ActiveBins placedBand)
open QG.Scalar.Integration.RegisteredEmission (PolygonCopies eventually_admitted_band)
open QG.Scalar.Geometry (CalibrationFit)

set_option autoImplicit false
set_option maxHeartbeats 3600000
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

local notation "X₀" => QG.Construction.ElementaryInputs.witness (elementaryInputs c)
set_option quotPrecheck false in
local notation "E₀" => (elementaryBoundary c).boundary.fock.energy

include S cal rad in
set_option backward.isDefEq.respectTransparency false in
/-- The fixed contribution only involves the binding and the table.
To apply the two-copy theorem before specifying any regular map, use
the available strip-fixing map in both slots of its test product. -/
private theorem fixed_before_regular {N : ℕ} {τ : ℝ}
    {sched : QG.Scalar.Binding.PrivateSchedule.Schedule X₀ QG.Scalar.Binding.radiusCalibration τ}
    {T : QG.Scalar.Binding.PrivateBinding.Table sched N} {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)}
    (M : QG.Scalar.Integration.Marked.Opening O) (H : M.Bounds) (V : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (o : OperatingData completedHilbert)
    (strips : QG.Scalar.Integration.RegisteredHead.OnStrips (base c) N V.map)
    {K : ℝ} (hK : 1 ≤ K) (rows : QG.Scalar.Integration.RegisteredHead.Rows c N K) :
    ∃ C ≥ (0 : ℝ), ∀ v y : completedHilbert.E,
      Graph ((X₀).F.energy.power (23/15)) v y →
      QG.Scalar.Integration.RegisteredHead.Mixed c (T.fixed.fixed ((QG.Scalar.Binding.PrivateBinding.bind T).map.symm v))
        (C * ‖y‖) := by
  let P := QG.Scalar.Integration.calibratedPrincipal S cal rad V V
  let F := M.family H P
  let p := (QG.Scalar.Integration.registeredPlans F m k).1
  let R := rareReturnRegisteredRadial S rad F rfl p o
  exact response_marked_fixed M H P p (RadialRegistration.operating S.core o)
    strips strips R hK rows

set_option backward.isDefEq.respectTransparency false in
/-- Both mixed graphs at the sharp incoming exponent for the actual
spectral identification, uniformly in the incident vector. -/
theorem eventually_response_selected_inverse (C₀ : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ {τ : ℝ}
      {sched : QG.Scalar.Binding.PrivateSchedule.Schedule X₀ QG.Scalar.Binding.radiusCalibration τ}
      {T : QG.Scalar.Binding.PrivateBinding.Table sched N} {O : QG.Scalar.Integration.RegisteredReserveInputs (.marked T)}
      (M : QG.Scalar.Integration.Marked.Opening O) (H : M.Bounds)
      (Q V : FactorMap (elementaryBoundary c))
      (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let P := QG.Scalar.Integration.calibratedPrincipal S cal rad (Z.regular Q) V
      let F := M.family H P
      let p := (QG.Scalar.Integration.registeredPlans F m k).1
      let o := operating S F ps G .final
      let X := QG.Scalar.Integration.finalCut F p o
      let f := QG.Scalar.Integration.registeredFactors F p o
      PolygonCopies M.generators C₀ N →
      ∀ {J₁ : ℝ} (d : Canonical.BH.HighClock X f J₁),
      N ≤ d.s.floor → ∀ {bins : Canonical.ClockEntry.Bins}, ActiveBins d bins →
      O.Q = (ofClock F p o d).Q V.map →
      QG.Scalar.Integration.RegisteredHead.OnStrips (base c) N V.map →
      (∀ i v, (QG.Scalar.Microscopic.EmissionBanks.depthPatch (base c) (true,i) 0).reads v → V.map v = v) →
      QG.Scalar.Integration.PowerOrderOn E₀ (Z.regular Q).map.symm univ (23/15) (23/15) →
      QG.Scalar.Integration.PowerOrderOn E₀ V.map.symm univ (23/15) 1 →
      ResponseInverseMixed (D.final F p o) completedSectors := by
  obtain ⟨K, hK, hDepths⟩ := eventually_admitted_band C₀
  obtain ⟨B₀, hB, hRows⟩ := QG.Scalar.Integration.RegisteredHead.rows c
  filter_upwards [hDepths, hRows, eventually_response_bank_series c C₀,
    QG.Scalar.Integration.eventually_registeredMovingFloor] with N depths rows series hn
  intro τ sched T O M H Q V m k ps G P F p o X f copies
    J₁ d hf bins active head strips radial hZ hV
  have hBank := series M.generators copies.tuples
  have hr := QG.Scalar.Integration.RegisteredOpeningColumns.openingFloor hn (le_refl N)
  obtain ⟨shift, adj⟩ := copies.shiftCuts ((by norm_num : (9:ℝ) ≤ 12).trans hr) depths
  have hg := (M.lateGrowth H P hK depths copies.tuples shift adj).2
  have band := placedBand F p o d active (QG.Scalar.Integration.RegisteredOpeningColumns.openingFloor hn hf) head
  have hFixed := fixed_before_regular S cal rad M H V m k o strips hB rows
  obtain ⟨C, hC, hLate⟩ := response_marked_late M P strips band radial hg hV hFixed hBank
  let R := rareReturnRegisteredRadial S rad F rfl p o
  have hEnds := (softParticlePrice_selected D S cal rad Z M H Q V m k ps G).2
  exact response_registered_inverse_mixed D F p o R hEnds hZ hC hLate

end QG.Scalar.Dynamics.Einstein
