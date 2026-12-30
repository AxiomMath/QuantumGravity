import QG.Scalar.Dynamics.Einstein.MarkedEinstein
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScalePath

/-! The marked application of the signed clock comparison. The radial
product is fixed by the same installation as the mixed inverse. -/

noncomputable section
open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Integration.RegisteredClockBlocks (ofClock ActiveBins)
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

set_option backward.isDefEq.respectTransparency false in
theorem eventually_einstein_of_frames (C₀ : ℝ) :
    let j := Barriers.threshold c (D.e.bound * D.e.small)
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
      let w := D.field F p o
      let e := D.background F p o
      let R := QG.Scalar.Integration.ChartRestriction.radial X D.positive D.chart
        (rareReturnRegisteredRadial S rad F rfl p o)
      PolygonCopies M.generators C₀ N →
      ∀ {J₁ : ℝ} (d : Canonical.BH.HighClock X f J₁) (E : FieldPrincipalEnclosure d),
      N ≤ d.s.floor → ∀ {bins : Canonical.ClockEntry.Bins}, ActiveBins d bins →
      (ofClock F p o d).OnCarrier V → O.Q = (ofClock F p o d).Q V.map →
      QG.Scalar.Integration.RegisteredHead.OnStrips (base c) N V.map →
      (∀ i v, (QG.Scalar.Microscopic.EmissionBanks.depthPatch (base c) (true,i) 0).reads v → V.map v = v) →
      QG.Scalar.Integration.JointOrders (completedSectors.fock c.hbar) Q.map →
      QG.Scalar.Integration.JointOrders (completedSectors.fock c.hbar) V.map →
      ∀ {A₀ A₁ : ℝ}, 1 ≤ A₀ → 1 ≤ A₁ →
      (∀ t ≥ (0:ℝ), ∀ v, boundedEnergy (base c) t v →
        boundedEnergy (base c) (A₀ * (1+t)) (Q.map v)) →
      (∀ t ≥ (0:ℝ), ∀ v, boundedEnergy (base c) t v →
        boundedEnergy (base c) (A₁ * (1+t)) (Q.map.symm v)) →
      (∀ t, 0 < t → QG.Scalar.Integration.PowerOrderOn E₀ V.map univ t t) →
      (∀ t η, 0 < t → 0 < η → QG.Scalar.Integration.PowerOrderOn E₀ V.map.symm univ (t+η) t) →
      j/2 ≤ J₁ →
      (∀ u ∈ E.generators, Canonical.BodyPlacement.Supported X₀ u
        (fun _ k _ => j/2 ≤ ∑ i, frequency c (k i)^2)) →
      (∀ {t : ℝ}, 1 ≤ t → ∀ v : completedHilbert.E,
        (∀ n, ∀ᵐ q ∂volume, completedSectors.wave n v q ≠ 0 →
          (freeTotal c.hbar q).1 ≤ c.mass*t ∧ ∀ i, frequency c (q i) < (t^4)⁻¹) →
        Q.map v = v) →
      (∀ U, Canonical.GoodFamily e U → FittedMarks w e D.S (D.factors F p o) completedSectors U) →
      OpeningFit w e (D.factors F p o) completedSectors S.design.windows →
      (∀ s, FixedList s → ResponseFrames w e (D.factors F p o) completedSectors s) →
      (∀ s, FixedList s → ∀ δ > (0 : ℝ), ResponseUpperRows w completedSectors s R δ) →
      Canonical.EinsteinLimit w e D.S := by
  intro j
  filter_upwards [eventually_einstein_of_marked_fits D S cal rad Z C₀,
    D.eventually_newtonSquare] with N tests square
  intro τ sched T O M H Q V m k ps G P F p o X f w e R copies
    J₁ d E hf bins active carrier head strips radial hQ hV A₀ A₁ ha hb forward backward place reverse
    threshold high outer marks opening frames rows
  have low := square M H P p o d E hf carrier head copies.tuples threshold high
  obtain ⟨hj,hj',_⟩ := comoving_selected_both D S cal rad Z M H Q V m k ps G low outer
  have clock := (soft_prices_selected D S cal rad Z M H Q V m k ps G).1
  have assigned : Assigned (D.final F p o) (D.factors F p o) :=
    (F.finalLaws.registeredAssignment p o (QG.Scalar.Integration.registeredFactors F p o) rfl rfl).1.2.2
  have bounds : Canonical.FactorBounds (D.factors F p o) :=
    F.controlsAt (cutPowerCore c) o p.registeredApproximation
  refine tests M H Q V m k ps G copies d E hf active carrier head strips radial hQ hV
    ha hb forward backward place reverse threshold high outer marks opening ?_ rows
  intro s hs
  exact response_fit_of_changes (A := lateShear c) (B := whiteBasis) rfl rfl assigned bounds
    hj hj' (win := S.design.windows) clock hs (frames s hs)

end QG.Scalar.Dynamics.Einstein
