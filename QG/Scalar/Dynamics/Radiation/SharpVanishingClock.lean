import QG.Scalar.Dynamics.Radiation.ThinShells.BroadSelectedFlat
import QG.Scalar.Dynamics.Radiation.Counting.SelectedPower

/-! Fitted prices on the selected word and the exit when the scaled clock stage vanishes. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Witness Boson QG.Approximation Fields QG.Spectral
open QG.Canonical.BindingRanges
open QG.Scalar.Geometry (CalibrationFit)
open QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)
open RegisteredEnergyOrigin (Probe Grants operating)
open private broad_flat_of_factors from QG.Scalar.Dynamics.Radiation.ThinShells.BroadSelectedFlat
open private powerHistory_of_factors from QG.Scalar.Dynamics.Radiation.SoftModes.PowerSelected
open private inverse_subpower_of_no_frequent_small from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetSplit
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {collision : CollisionData} (S : RadialRegistration.Selection c collision)
    {σ : ℝ} {ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j}
    (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
      S.blocks.trialPower (einsteinTable c ℓ hℓ))
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    (rad : PhysicalRadialBounds S.low U)
    {a j₀ : ℕ} {ε : ℝ} {cube : WickVertexCubeFamily a}
    (Z : RegisteredSplitting.Choice c cube 25 ε j₀ S.design.windows)
    (V : FactorMap (elementaryBoundary c))
    (binding clock occupied emission : FactorMap (elementaryBoundary c))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants)
    {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)

open RegisteredSplitting (outerWord)
open RegisteredNearby (NewtonRows PhysicalWord)

variable {δ : ℝ} {visible : ℕ}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D₀ D₁ : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (Q : PhysicalWord S Y motion s first D₀ D₁ shell)

set_option backward.isDefEq.respectTransparency false in
private theorem clock_fitted_prices
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hδ : 0 < δ) :
    let U := outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R
    let P := calibratedPrincipal S cal rad (Z.regular U) V
    let F := P.extend binding clock occupied emission
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let w := D.field F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    let f := D.factors F plans.1 (op .final)
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    PowerPlacementFix (base c) S.design.windows U.map →
    ∀ {d r}, closing c d → Canonical.ReturnWave e d r →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
        (∀ φ : ℕ → ℕ, StrictMono φ → subpower atTop (L ∘ φ) (fun n => |b (φ n)|⁻¹) 0 →
          (∃ ε > (0:ℝ), ∀ᶠ n in atTop,
            ε ≤ (b (φ n))^2 * (1+(S.design.windows.stage ((L (φ n))^5):ℝ))) →
          ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
            BroadFittedPath e f completedSectors (lateShear c) d (L ∘ φ ∘ ψ) (b ∘ φ ∘ ψ)) →
        ∀ {P : ℕ → Prop}, (∃ᶠ n in atTop, P n) →
          ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, P (φ n)) ∧ ∃ y grad fit,
            FittedEndpoint e d (L ∘ φ) (b ∘ φ) y grad fit ∧
            FittedChargePrices w f completedSectors d (L ∘ φ) (b ∘ φ) y grad fit ∧
            FittedMomentPrices w f completedSectors d (L ∘ φ) (b ∘ φ) y grad fit := by
  intro U P F plans op w e f paid R hR square power d r hd hr L b hs ht far test hTest
  let x := D.final F plans.1 (op .final)
  have hCal := RegisteredOpeningColumns.calibratedAt S cal rad F plans.1 plans.2 ps G rfl rfl
  have hPart (v : x.H.E) (hv : boundedEnergy x 1 v) : f.particle v = v :=
    (hCal.fixed v (Or.inr (Or.inl hv))).1
  have hAssigned : Assigned x f := (F.finalLaws.registeredAssignment plans.1 (op .final)
    (registeredFactors F plans.1 (op .final)) rfl rfl).1.2.2
  have hBounds : Canonical.FactorBounds f :=
    F.controlsAt (cutPowerCore c) (op .final) plans.1.registeredApproximation
  have hPay : ∀ᶠ l in atTop, rareReturn_scheduledClosing_stageThreshold
      (S.design.windows.stage l) ≤ l := eventually_atTop.2 ⟨_, paid⟩
  have hSignal {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : SmallSignal (L ∘ φ) (b ∘ φ) :=
    ⟨hs.1.comp hφ, hs.2.comp hφ⟩
  have hBroadPrices {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
      (hb : subpower atTop (L ∘ φ) (fun n => |b (φ n)|⁻¹) 0)
      (hPath : BroadFittedPath e f completedSectors (lateShear c) d (L ∘ φ) (b ∘ φ)) :
      ∃ y grad fit, FittedEndpoint e d (L ∘ φ) (b ∘ φ) y grad fit ∧
        FittedChargePrices w f completedSectors d (L ∘ φ) (b ∘ φ) y grad fit ∧
        FittedMomentPrices w f completedSectors d (L ∘ φ) (b ∘ φ) y grad fit :=
    BroadFittedPath.prices (x := x) (e := e) w (lateShear c) completedSectors whiteBasis
      rfl hAssigned hBounds hR square hPart hd hr (hSignal hφ) (ht.comp hφ) hb hPath
  obtain ⟨φ, hφ, hTest⟩ := extraction_of_frequently_atTop hTest
  by_cases hSmallFreq : ∃ a : ℕ, 128 ≤ a ∧
      ∃ᶠ n in atTop, |b (φ n)| ≤ (L (φ n))^(-(16 : ℝ)/a)
  · obtain ⟨a, ha, hFreq⟩ := hSmallFreq
    obtain ⟨ψ, hψ, hSmall⟩ := extraction_of_frequently_atTop hFreq
    have hTop := (hφ.comp hψ).tendsto_atTop
    obtain ⟨y, hy⟩ := powerHistory_of_factors S cal rad Z U V binding clock occupied emission
      m k ps G D hR square power hd hr (hSignal hTop) (ht.comp hTop) a ha
      (Eventually.of_forall hSmall)
    exact ⟨φ ∘ ψ, hφ.comp hψ, fun n => hTest (ψ n), y, y, _, hy⟩
  · have hTop := hφ.tendsto_atTop
    have hBroad := inverse_subpower_of_no_frequent_small (hs.1.comp hTop) hSmallFreq
    let stageProduct (n : ℕ) := (b n)^2 * (1+(S.design.windows.stage ((L n)^5):ℝ))
    by_cases hZero : Tendsto (stageProduct ∘ φ) atTop (𝓝 0)
    · have hPath := broad_flat_of_factors S cal rad Z V binding clock occupied emission
        m k ps G D Q hF hPay hδ power (hSignal hTop) hZero hd hr
      exact ⟨φ, hφ, hTest, hBroadPrices hTop hBroad hPath⟩
    · have hFreq : ∃ ε > (0:ℝ), ∃ᶠ n in atTop, ε ≤ stageProduct (φ n) := by
        by_contra hNo
        apply hZero
        apply tendsto_order.2
        refine ⟨fun ε hε => Eventually.of_forall (fun n => hε.trans_le ?_), ?_⟩
        · dsimp only [Function.comp_apply, stageProduct]
          positivity
        · intro ε hε
          exact (not_frequently.mp fun hFrequent => hNo ⟨ε, hε, hFrequent⟩).mono
            fun _ hn => lt_of_not_ge hn
      obtain ⟨ε, hε, hFreq⟩ := hFreq
      obtain ⟨ψ, hψ, hLower⟩ := extraction_of_frequently_atTop hFreq
      have hBroad' : subpower atTop (L ∘ φ ∘ ψ) (fun n => |b (φ (ψ n))|⁻¹) 0 :=
        fun η hη => hψ.tendsto_atTop.eventually (hBroad η hη)
      obtain ⟨χ, hχ, hPath⟩ := far (φ ∘ ψ) (hφ.comp hψ) hBroad'
        ⟨ε, hε, Eventually.of_forall hLower⟩
      have hMono := hφ.comp (hψ.comp hχ)
      exact ⟨φ ∘ ψ ∘ χ, hMono, fun n => hTest (ψ (χ n)),
        hBroadPrices hMono.tendsto_atTop
          (fun η hη => hχ.tendsto_atTop.eventually (hBroad' η hη)) hPath⟩

set_option backward.isDefEq.respectTransparency false in
private theorem vanishing_clock_exit
    (hF : QG.Scalar.Laboratory.NewtonLocalRotation Z motion)
    (hδ : 0 < δ)
    (particle : ∀ p ≥ (0:ℝ), PowerOrderOn (base c).F.energy cal.particle.map univ p p ∧
      PowerOrderOn (base c).F.energy cal.particle.map.symm univ p p) :
    let U := outerWord Q.U₀ Q.Ug Q.Sa Q.Ss Q.R
    let P := calibratedPrincipal S cal rad (Z.regular U) V
    let F := P.extend binding clock occupied emission
    let plans := registeredPlans F m k
    let op := operating S F ps G
    let w := D.field F plans.1 (op .final)
    let e := D.background F plans.1 (op .final)
    PhysicalShift w →
    (∀ t ≥ Canonical.CellRegion.scale S.blocks.trialPower,
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t) →
    ∀ {R : ℝ}, 0 < R → RareReturnPrefixSquareFixation F R →
    PowerPlacementFix (base c) S.design.windows U.map →
    ∀ {d r}, closing c d → Canonical.ReturnWave e d r →
      ∀ {L b}, SmallSignal L b → Tendsto (countScale L b) atTop atTop →
        Tendsto (fun n => (b n)^2 * (1+(S.design.windows.stage ((L n)^5):ℝ))) atTop (𝓝 0) →
        LargeExit w d r L b := by
  intro U P F plans op w e shift paid R hR square power d r hd hr L b hs ht hClock
  let x := D.final F plans.1 (op .final)
  let f := D.factors F plans.1 (op .final)
  let radial := rareReturnRegisteredRadial S rad F rfl plans.1 (op .final)
  have hCal := RegisteredOpeningColumns.calibratedAt S cal rad F plans.1 plans.2 ps G rfl rfl
  have hPrescription : LowerClockPrescription radial.low :=
    (rareReturn_registered_radial_lowerGain S rad F rfl plans.1 (op .final)).2.1
  obtain ⟨d₀, hd₀, hRadial, _⟩ :=
    closingList_registered_radial_homogeneous hCal.core hCal.generator radial hPrescription
  have hPart (v : x.H.E) (hv : boundedEnergy x 1 v) : f.particle v = v :=
    (hCal.fixed v (Or.inr (Or.inl hv))).1
  have hEnergy (p : ℝ) (hp : 0 ≤ p) : PowerOrderOn x.F.energy x.energyMap univ p p :=
    (sharpTrueEnergy_registered F plans.1 (op .final) hCal hp (particle p hp)).1
  have hAssigned : Assigned x f := (F.finalLaws.registeredAssignment plans.1 (op .final)
    (registeredFactors F plans.1 (op .final)) rfl rfl).1.2.2
  apply largeExit_of_extraction w d r
  intro test hTest
  have hFar := clock_fitted_prices S cal rad Z V binding clock occupied emission m k ps G
    D Q hF hδ paid hR square power hd hr hs ht
  obtain ⟨φ, hφ, hTest, hPrices⟩ := hFar (by
    intro ψ hψ _ hLower
    obtain ⟨ε, hε, hLower⟩ := hLower
    have hUpper := (tendsto_order.mp (hClock.comp hψ.tendsto_atTop)).2 ε hε
    obtain ⟨n, hn, hn'⟩ := (hLower.and hUpper).exists
    exact (not_lt_of_ge hn hn').elim) hTest
  have hTop := hφ.tendsto_atTop
  exact ⟨φ, hTest, largeExit_of_fitted_point w f completedSectors rfl hAssigned shift hEnergy
    (particle 1 zero_le_one).1 hPart hd₀ hRadial hd hr
    ⟨hs.1.comp hTop, hs.2.comp hTop⟩ (ht.comp hTop) hPrices⟩

end QG.Scalar.Dynamics.Radiation
