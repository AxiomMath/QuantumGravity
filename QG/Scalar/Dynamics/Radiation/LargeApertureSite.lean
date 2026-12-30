import QG.Scalar.Dynamics.Radiation.ClosingListBindingRows
import QG.Scalar.Dynamics.Radiation.ClosingListBindingWord
import QG.Scalar.Dynamics.Radiation.LargeApertureWord
import QG.Scalar.Dynamics.Radiation.AperturePath
import QG.Scalar.Dynamics.Radiation.LargeBindingSite
import QG.Scalar.Dynamics.Radiation.LargeRadiationStage
import QG.Scalar.Dynamics.Radiation.ThinShells.BroadThinShell
import QG.Scalar.Fields.Newton.Angular.HighConeWidth
import QG.Scalar.Integration.Experiments.RegisteredMeasuredPrices
import QG.Scalar.Scattering.RegisteredBookPair

/-! A physical radiation site on the paid angular profile. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields QG.Spectral
open QG.Scalar.Integration QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredContinuation
open Scattering Scattering.ParticleCalibration
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private pairSchedule from QG.Scalar.Scattering.RegisteredBookPair

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

/-- The same physical site with its installed angular price. -/
theorem exists_aperture_site (c : Constants) {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) (aCap : ℝ) (ha : 0 < aCap) :
    ∃ (A : CollisionData) (ρ : ℝ) (collision : SmoothMixedCollision c A ρ)
      (bits : ℕ → ℕ) (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
      (T : Aperture.Trial S.fit completedSectors bits (highConeFloor c) 1)
      (U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve))
      (hU : U.fit = S.fit) (F : FactorFamily (elementaryBoundary c))
      (E : ScheduleInputs) (cost rate old : ℕ → ℝ),
    Aperture.Angular S.design T.stages ∧
    F.radial = RadialRegistration.factor S.core (S.bounds U hU) ∧
    S.blocks.a ≤ aCap ∧ S.blocks.a ≤ broadThinCap c ∧ S.blocks.a ≤ highConeCap c ∧
    (∀ᶠ j in atTop, bits j ≤ j) ∧ TrialOnsets S.design.windows ∧
    WindowTests E (newtonWindowCost cost rate) S.design.windows S.blocks.trialPower ∧
    (∀ᶠ j in atTop, highSignedRate c 1 (highConeFloor c) S.blocks.a bits old j ≤ |rate j|) ∧
    (∀ᶠ j in atTop, broadThinCost bits (highConeFloor c) j ≤ |rate j|) ∧
    ∀ (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let plans := registeredPlans F m k
      let op := operating S F ps G
      let w := D.field F plans.1 (op .final)
      let e := D.background F plans.1 (op .final)
      let f := D.factors F plans.1 (op .final)
      RegisteredPair F plans.1 plans.2 (op .final) (op .stopped) ∧
      Assigned (D.final F plans.1 (op .final)) f ∧ Canonical.Linearizes e D.S ∧
      Canonical.SharpReturns w e ∧ LowClockLimits S.design.windows w e ∧
      ((∀ {L b}, SmallSignal L b →
        (∃ ε > (0:ℝ), ∀ᶠ n in atTop,
          ε ≤ (b n)^2 * (1+(S.design.windows.stage ((L n)^5):ℝ))) →
        BroadFarSteps S.design.windows (1/2) S.blocks.a D.e e f completedSectors L b
          (fun _ _ => True)) →
        Canonical.Radiation w e) := by
  let widths := highConeFloor c
  let ℓ := registeredClockGrowth
  have hℓ : ∀ j, 0 < ℓ j := registeredClockGrowth_slow.2.2
  let cost := einsteinEnergyStageCost c (sharpTrueEnergy_paid_particle c ℓ hℓ).choose
    rareReturn_scheduledClosing_stageThreshold
  let price : ℕ → ℕ → ℝ := fun _ _ => 1
  let rate := Marked.measuredRate c 1 widths (broadThinJointCost widths price)
  have hCaps := lt_min ha (lt_min (broadThinCap_pos c) (high_cone_cap c).1)
  obtain ⟨A,ρ,collision,bits,n,j₀,visible,cube,motion,shell,S,Z,Y,cal,onsets,
    small,hm,hh,hLayer,tends,margin,_,aperture,chosen,wick,slow,paidWindows,late,rotation,hWord⟩ :=
    exists_aperture_word c _ hCaps pairSchedule widths cost
      (fun a bits F => highStageRate (rate a bits) (highProfileExteriorCost c a F))
      (high_cone_floor c) ℓ hℓ (fun _ => le_max_left ..)
  obtain ⟨hCap,hThin,hCone⟩ := (le_min_iff.mp small).imp_right le_min_iff.mp
  have windows : WindowTests pairSchedule (newtonWindowCost cost (rate S.blocks.a bits))
      S.design.windows S.blocks.trialPower :=
    high_stage_windows (old := rate S.blocks.a bits)
      (price := highProfileExteriorCost c S.blocks.a S.fit.region.profiles)
      paidWindows (fun _ => le_abs_self _)
  obtain ⟨trial,angular⟩ :=
    Aperture.trial_of_prices S aperture chosen one_pos tends (high_cone_floor c) wick margin paidWindows
  let old := newtonSignedRate c 1 widths S.blocks.a bits
  obtain ⟨hRate,hThinRate,_⟩ := radiation_stage_prices (price := price) (old := old)
    (high_cone_floor c) slow windows
  obtain ⟨N,τ,sched,table,s,first,d,d',word,I,U,hU,hI,prices,regular,low,square,rows,hr,hB⟩ :=
    exists_binding_site S cal onsets hWord hm hh hLayer zero_le_one (eventually_binding_rows c)
  let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
  let rad := S.bounds U hU
  let P := calibratedPrincipal S cal rad (Z.regular Q) I
  let F := P.extend (QG.Scalar.Binding.PrivateBinding.bind table) I I I
  have pay (t : ℝ) (ht : Canonical.CellRegion.scale S.blocks.trialPower ≤ t) :
      rareReturn_scheduledClosing_stageThreshold (S.design.windows.stage t) ≤ t :=
    (le_max_left _ _).trans ((newton_window_rate windows).1 t ht).1
  refine ⟨A,ρ,collision,bits,S,trial,U,hU,F,pairSchedule,cost,rate S.blocks.a bits,old,
    angular,rfl,hCap,hThin,hCone,slow,onsets,windows,hRate,hThinRate,?_⟩
  intro m k ps G plans op w e f
  have pair := (S.registeredLowIdentity cal rad F.regular F.placement F.binding F.clockRotation
    F.occupied F.emission m k (op .final) (op .stopped)).1
  refine ⟨pair,pair.1.2.2,D.linearizes,?_⟩
  obtain ⟨sharp,lower,radiation⟩ := radiation_of_binding_paths D S (by norm_num)
    windows onsets late rotation word prices table hU zero_le_one cal m k ps G
    I hI regular one_pos low square rows hr hB
  refine ⟨sharp,lower,?_⟩
  intro far
  exact radiation (Aperture.paths D S trial (by norm_num) onsets rotation word prices hU cal m k ps G
    I (QG.Scalar.Binding.PrivateBinding.bind table) I I I pay far)

end QG.Scalar.Dynamics.Radiation
