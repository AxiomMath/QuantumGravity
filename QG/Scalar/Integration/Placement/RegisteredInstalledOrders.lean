import QG.Scalar.Integration.Placement.RegisteredProductOrders
import QG.Scalar.Integration.Calibration.RegisteredLateCharge
import QG.Scalar.Integration.Placement.RegisteredPhysicalGrowth
import QG.Scalar.Integration.Placement.RegisteredOrderedSelection
import QG.Scalar.Integration.Placement.RegisteredCutCores

/-! Power bounds on the registered product and both cuts. Use one collision, calibration,
splitting choice and two-sided clock carrier on the mixed copies. Allow a positive loss for
inverse placement as in `sp:I:lem:power`. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Integration.RegisteredOpeningColumns

open ScalarModel Witness Boson QG.Approximation
open QG.Scalar.Geometry (CalibrationFit)
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredEnergyOrigin (Probe Grants operating)
open ScalarModel.BH Fields
open Canonical.BH.IdleLaw (Live Feed)
open RegisteredClockBlocks (ofClock ActiveBins)
open RegisteredHead (OnStrips)
open QG.Scalar.Microscopic.PhysicalAdmittedDepths (mixedLevels)
open QG.Scalar.Microscopic.PhysicalAdmittedSignedGram (admitted_apart admitted_transport)
open QG.Scalar.Binding.GlobalTableSpectrum (floor)
open private powerOrder_trans from QG.Scalar.Integration.Placement.RelativeOrders

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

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
    {n : ℕ} {C τ : ℝ}
    {D : QG.Scalar.Binding.BindingReserveInputs.Data (base c) QG.Scalar.Binding.radiusCalibration n C τ}
    {O : RegisteredOccupiedInputs D} (L : RegisteredOpeningColumns O) (H : L.Bounds)
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)

set_option quotPrecheck false in
local notation "E" => (elementaryBoundary c).boundary.fock.energy
local notation "π₀" => completedSectors.fock c.hbar

/-- The opening floor for the fixed reserve also pays the first
active clock. -/
theorem openingFloor {j : ℕ} (hn : 5 * ((floor n : ℝ) + 1/2)^4 ≤ r n)
    (hf : n ≤ j) : 12 ≤ r j := by
  have h₁ : (1024:ℝ) ≤ floor n := by exact_mod_cast (le_max_left 1024 n)
  calc
    _ ≤ 5 * (2:ℝ) ^ 4 := by norm_num
    _ ≤ 5 * ((floor n : ℝ) + 1/2)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by linarith) _) (by norm_num)
    _ ≤ r n := hn
    _ ≤ _ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hf

/-- The two clock prices for the calibrated three-map product. Only
the forward affine bound of the outer regular map is needed here. -/
theorem principalClockOrders
    {A₀ : ℝ} (ha : 1 ≤ A₀)
    (forward : ∀ d ≥ (0:ℝ), ∀ v, boundedEnergy (base c) d v →
      boundedEnergy (base c) (A₀ * (1+d)) (Q.map v))
    (place : ∀ t, 0 < t → PowerOrderOn E V.map univ t t)
    (reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E V.map.symm univ (t+η) t) :
    let P := calibratedPrincipal S cal b (Z.regular Q) V
    let F := L.family H P
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    let X := finalCut F p o
    let f := registeredFactors F p o
    PowerOrderOn X.F.energy (registeredPrincipalProduct f) univ 1 1 ∧
      PowerOrderOn X.F.energy f.placement.symm univ 7 6 := by
  intro P F p o X f
  have hw := calibratedAt S cal b F p (registeredPlans F m k).2 ps G rfl rfl
  obtain ⟨R, hR⟩ := hw.radial
  have hr := (registeredRadialProduct_power F p o R (hR false) zero_le_one).1
  have hQ := RegisteredSplitting.affine (x := base c) (U := Q.map) ha forward zero_le_one
  have hz := powerOrder_trans (Z.orders zero_le_one).1 hQ
  refine ⟨powerOrder_trans (powerOrder_trans (place 1 zero_lt_one) hz) hr, ?_⟩
  have h₀ := reverse 6 1 (by norm_num) zero_lt_one
  norm_num at h₀
  exact h₀

/-- The polar plans may have different floors. Read both graphs on
the same active clock and the literal stationary opening, for every
requested real order. -/
theorem installedOrders :
    let P := calibratedPrincipal S cal b (Z.regular Q) V
    let F := L.family H P
    let p := (registeredPlans F m k).1
    let q := (registeredPlans F m k).2
    let o := operating S F ps G
    let X := finalCut F p (o .final)
    let Y := stoppedCut F q (o .stopped)
    let f := registeredFactors F p (o .final)
    let w := Fields.field F.finalLaws p (o .final)
    ∀ {K : ℝ} (_hK : 17 ≤ K) (_bands : RegisteredEmission.AllDepths C K n)
    (_hn : 5 * ((floor n : ℝ) + 1/2)^4 ≤ r n)
    {J : ℝ} {barrier : Barrier} {Y₀ : Canonical.BH.System w f J barrier}
    (W : QG.Scalar.Microscopic.PhysicalStationaryOpening.Family Y₀)
    {feed : ∀ s : Live Y₀, Feed QG.Scalar.Binding.radiusCalibration (W.table.atKey s)}
    {IZ : Iso (X).H (X).H}
    (copies : ∀ s : Live Y₀, Canonical.EmissionSpace.Copies QG.Scalar.Binding.radiusCalibration
      (W.table.atKey s).initial (feed s).bodies.τ (feed s).bodies.C
      (W.table.atKey s).d (W.table.atKey s).polygonShapes IZ)
    (_hf : n ≤ Y₀.clock.s.floor) (_hC : ∀ s, (feed s).bodies.C ≤ max C (r s.val.1 ^ (1/10:ℝ)))
    (_hgen : L.generators.generators =
      QG.Scalar.Microscopic.PhysicalAdmittedDepths.generators (T := W.table) (feed := feed) copies)
    (_source : L.bank.source = mixedLevels (T := W.table) (feed := feed) copies
      (registeredPhysicalSources L.sources F p (o .final))
      (admitted_apart W feed copies) (admitted_transport W feed copies))
    {M : Canonical.ClockEntry.Bins} (_bins : ActiveBins Y₀.clock M)
    (_carrier : (ofClock F p (o .final) Y₀.clock).OnCarrier V)
    (_head : O.Q = (ofClock F p (o .final) Y₀.clock).Q V.map)
    (_strips : OnStrips (base c) n V.map)
    (_radial : ∀ j v, (QG.Scalar.Microscopic.EmissionBanks.depthPatch (base c) (true,j) 0).reads v → V.map v = v)
    (_hQ : JointOrders π₀ Q.map) (_hV : JointOrders π₀ V.map)
    {A₀ A₁ : ℝ} (_ha : 1 ≤ A₀) (_hb : 1 ≤ A₁)
    (_forward : ∀ d ≥ (0:ℝ), ∀ v, boundedEnergy (base c) d v →
      boundedEnergy (base c) (A₀ * (1+d)) (Q.map v))
    (_inverse : ∀ d ≥ (0:ℝ), ∀ v, boundedEnergy (base c) d v →
      boundedEnergy (base c) (A₁ * (1+d)) (Q.map.symm v))
    (_place : ∀ t, 0 < t → PowerOrderOn E V.map univ t t)
    (_reverse : ∀ t η, 0 < t → 0 < η → PowerOrderOn E V.map.symm univ (t+η) t),
    RegisteredProductOrders F ∧ RegisteredCutOrders X ∧ RegisteredCutOrders Y := by
  intro P F p q o X Y f w K hK bands hn J barrier Y₀ W feed IZ copies hf hC hgen source
    M bins carrier head strips radial hQ hV A₀ A₁ ha hb forward inverse place reverse
  have hp : F.particle = cal.particle := rfl
  have hr : F.radial = RadialRegistration.factor S.core b := rfl
  have hw := calibratedAt S cal b F p q ps G hp hr
  obtain ⟨g, hg, tuples⟩ := L.physicalGrowth H P hK bands hn F p (o .final)
    W (feed := feed) copies hf hC hgen source
  have h₀ := openingFloor hn hf
  exact L.productOrders H P p q (o .final) (o .stopped) g hg tuples bands
    Y₀.clock bins h₀ carrier head strips radial hw (Z.numberGraphs Q hQ) hV
    (Z.regularPowers Q ha hb forward inverse) (RegisteredSplitting.placementPowers V place reverse)

end QG.Scalar.Integration.RegisteredOpeningColumns
