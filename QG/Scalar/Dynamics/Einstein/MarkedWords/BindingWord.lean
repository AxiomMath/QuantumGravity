import QG.Scalar.Dynamics.Einstein.MarkedWords.BindingConfined
import QG.Scalar.Dynamics.Einstein.MarkedWords.BindingKick
import QG.Scalar.Dynamics.Einstein.MarkedWords.BindingSelected
import QG.Scalar.Dynamics.Einstein.FactorEinstein
import QG.Scalar.Dynamics.Einstein.MeasuredSteps
import QG.Scalar.Dynamics.Radiation.ClosingListBindingWord
import QG.Scalar.Dynamics.Radiation.LargeBindingSite
import QG.Scalar.Integration.Experiments.RegisteredDatedFloor
import QG.Scalar.Integration.Calibration.SelectedOrderedGate
import QG.Scalar.Laboratory.NewtonBindingBounds
import QG.Scalar.Laboratory.NewtonPlacementOrders

/-! Volume II · Motion, relative energy and response on the local binding cut. Choose the
clock, word and frame on the measured trial at the same distances as radiation. No mounted
head or laboratory action is needed. -/

noncomputable section

open Filter Set
open scoped NNReal

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields
open QG.Scalar.Integration QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredContinuation
open Scattering Scattering.ParticleCalibration
open Scattering.AnnularFrame (PrecompactUnitaryFamily)
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredEnergyOrigin (operating Probe Grants)
open QG.Scalar.Geometry (CalibrationFit)
open private square_interval from QG.Scalar.Integration.Experiments.RegisteredDatedFloor

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- The calibration pays the particle map at every positive order and
the shrinking-clock floor on the same windows. -/
def bindingStageCost (c : Constants) {ℓ : ℕ → ℝ} (hℓ : ∀ j, 0 < ℓ j) : ℕ → ℝ :=
  einsteinEnergyStageCost c (Radiation.sharpTrueEnergy_paid_particle c ℓ hℓ).choose
    Radiation.rareReturn_scheduledClosing_stageThreshold

/-- All readings on the selected cut that precede the two large-clock
comparisons. The local records may be chosen after the physical field. -/
def BindingReadings {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    (F : FactorFamily (elementaryBoundary c))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants) : Prop :=
  let p := (registeredPlans F m k).1
  let q := (registeredPlans F m k).2
  let o := operating S F ps G
  let x := D.final F p (o .final)
  let w := D.field F p (o .final)
  let e := D.background F p (o .final)
  let f := D.factors F p (o .final)
  RegisteredPair F p q (o .final) (o .stopped) ∧
    ScalarContinuum x ∧ Assigned x f ∧ Canonical.FactorBounds f ∧ RegisteredCutOrders x ∧
    Canonical.Linearizes e D.S ∧ Canonical.RadialAssignment.Selected w f ∧
    Canonical.Scattering w f ∧ RelativeEnergy w ∧ Canonical.SharpReturns w e ∧
    Radiation.LowClockLimits S.design.windows w e

private theorem binding_readings {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A)
    {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
    (F : FactorFamily (elementaryBoundary c))
    (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants) :
    let p := (registeredPlans F m k).1
    let o := operating S F ps G .final
    let w := D.field F p o
    let e := D.background F p o
    let f := D.factors F p o
    RegisteredCutOrders (D.final F p o) →
      Canonical.RadialAssignment.Selected w f → Canonical.Scattering w f →
      RelativeEnergy w → Canonical.SharpReturns w e →
      Radiation.LowClockLimits S.design.windows w e → BindingReadings S D F m k ps G := by
  intro p o w e f orders selected scattering relative sharp lower
  let q := (registeredPlans F m k).2
  let stopped := operating S F ps G .stopped
  have pair := registerPair F p q o stopped
  have h := pair.1.1
  exact ⟨pair,⟨ChartRestriction.fit (finalCut F p o) D.positive D.chart h.1,h.2⟩,
    pair.1.2.2,pair.2.1,orders,D.linearizes,selected,scattering,relative,sharp,lower⟩

set_option backward.isDefEq.respectTransparency false in
/-- On a fixed physical trial choose the clock and all late factors.
The distance function can price the reached orbits before registration.
Both orders of the binding change use the same enclosure. -/
theorem eventually_binding_word {n : ℕ} (c : Constants) (cube : WickVertexCubeFamily n) :
    ∃ shell : ℕ → Op completedHilbert, ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
    ∀ {A : CollisionData} {ρ : ℝ} (collision : SmoothMixedCollision c A ρ),
      A.adjust = 0 →
      (∀ {x : Realized c} (p : Packets x), LateOrdinaryRows p (adjusted A collision.adjustment)) →
    ∀ (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
      {bits : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
      (_trial : ChosenTrial S.fit completedSectors bits widths C),
      S.blocks.a ≤ openingScaleCap c → S.mesh.B < 1 → S.mesh.B < S.design.windows.high →
      (2:ℝ)^(1+1 : ℕ) ≤ S.design.windows.high → FittedFieldAction S.fit →
      (∀ e ≥ S.fit.region.carrierStart, c.mass * r visible / 2 < c.mass * e ∧
        (Real.log e)^3 / e ≤ 1) →
    ∀ {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a), 0 < δ →
      ∀ {E : ScheduleInputs} {rate ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j},
      WindowTests E (newtonWindowCost (bindingStageCost c hℓ) rate)
        S.design.windows S.blocks.trialPower →
      TrialOnsets S.design.windows → S.design.windows.stage (2^S.blocks.trialPower) < j₀ →
      ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion →
      ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ (cal : Calibration c S.design.windows S.fit.region.carrierStart σ
          S.blocks.trialPower (einsteinTable c ℓ hℓ))
        {r₀ cap horizon : ℝ} (D₀ : RegisteredSlab c r₀ cap horizon)
        (distance : Schedule → ℕ → ℝ),
    let D := newtonKickSlab D₀ S.fit.region.a_pos
    ∃ (s : Schedule) (first : ℕ) (d d' : ℕ → ℝ)
      (word : PhysicalWord S Y motion s first d d' shell),
      distance s ≤ d ∧
    ∃ (N : ℕ) (τ : ℝ)
      (sched : QG.Scalar.Binding.PrivateSchedule.Schedule (elementaryInputs c).witness QG.Scalar.Binding.radiusCalibration τ)
      (T : QG.Scalar.Binding.PrivateBinding.Table sched N) (I : FactorMap (elementaryBoundary c))
      (U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve))
      (hU : U.fit = S.fit),
    let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
    let P := calibratedPrincipal S cal (S.bounds U hU) (Z.regular Q) I
    let F := P.extend (QG.Scalar.Binding.PrivateBinding.bind T) I I I
    I.map = LinearIsometryEquiv.refl ℂ completedHilbert.E ∧
    ∀ (m k : ℕ → ℕ) (ps : CalibrationFit → List Probe) (G : Grants),
      let p := (registeredPlans F m k).1
      let o := operating S F ps G .final
      let w := D.field F p o
      let e := D.background F p o
      BindingReadings S D F m k ps G ∧
      (MeasuredSteps word D F p o → Canonical.EinsteinLimit w e D.S ∧ Canonical.Radiation w e) := by
  obtain ⟨shell,_,rays⟩ := physical_rays c cube
  refine ⟨shell,?_⟩
  filter_upwards [rays,eventually_einstein_factors c cube true true,
    Radiation.eventually_radiation_ready c cube] with visible positions stagesE stagesR
  filter_upwards [stagesE,stagesR] with j₀ readyE readyR
  intro A ρ collision hAdj ordinary S bits widths C trial hScale hm hh hLayer fitted start η δ Z Y hδ
    E rate ℓ hℓ prices onsets late motion rotation σ hσ cal r₀ cap horizon D₀ distance D
  let j := Barriers.threshold c (D.e.bound * D.e.small)
  have hj : 0 < j := Barriers.threshold_pos c _
  have hR := Real.sqrt_pos.mpr (half_pos hj)
  have paid := (newton_window_rate prices).1
  have particle := (Radiation.sharpTrueEnergy_paid_particle c ℓ hℓ).choose_spec.2 σ hσ E
    Radiation.rareReturn_scheduledClosing_stageThreshold paid cal
  have pay : ∀ᶠ l in atTop, Radiation.rareReturn_scheduledClosing_stageThreshold
      (S.design.windows.stage l) ≤ l :=
    eventually_atTop.2 ⟨_,fun l hl => (le_max_left _ _).trans (paid l hl).1⟩
  let τ : ℝ := 1/2048
  have hτ : τ ∈ Ioc (0 : ℝ) (1/2048) := ⟨by norm_num [τ],le_rfl⟩
  obtain ⟨sched,_⟩ := QG.Scalar.Binding.PrivateSchedule.exists_schedule (elementaryInputs c).witness
    QG.Scalar.Binding.radiusCalibration hτ.1 hτ.2 Nat.succ
  obtain ⟨_,_,_,_,tables⟩ := Marked.eventually_tables c hτ sched
  obtain ⟨N,⟨T,_⟩,strips,square,binding,rowsAt⟩ :=
    (tables.and (Z.outer_strips.and ((SquareCap.eventually_markedRows c _ hR.le).and
      ((newton_binding_bounds c hj.le).and (eventually_binding_confined c))))).exists
  let s := registeredBaseClock N registeredClockGrowth registeredClockGrowth
    registeredClockGrowth_slow registeredClockGrowth_slow registeredClockGrowth_aperture
  have normalized (k : ℕ) (hk : s.floor ≤ k) :
      s.χ k = fun t => normalizedScheduleGate (t / r k) := selectedGate_eq_normalized s hk
  obtain ⟨first,position,energy,detector⟩ :=
    ((positions S Y rotation s onsets start).and
      ((readyE D₀ S trial Y hδ hScale prices onsets pay rotation s normalized).and
        (readyR S Y hδ onsets rotation pay))).exists
  obtain ⟨_,_,_,_,chooseWord⟩ := position
  obtain ⟨space,species,_,placeWord⟩ := chooseWord (fun _ => ∅) (fun _ => isCompact_empty)
    (fun j => 4+j) (fun j => ((2:ℝ)^j)⁻¹) (fun _ => by positivity)
  obtain ⟨d₀,d₁,h₀,h₁,einstein⟩ := energy (space ⊔ distance s) species
  obtain ⟨d,d',hd,hd',radPrice⟩ := detector s d₀ d₁
  obtain ⟨_,⟨word⟩⟩ := placeWord d d' (le_sup_left.trans (h₀.trans hd)) (h₁.trans hd')
  refine ⟨s,first,d,d',word,le_sup_right.trans (h₀.trans hd),?_⟩
  let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
  obtain ⟨I,hI,tail⟩ := newton_binding_tail word T
  let B := QG.Scalar.Binding.PrivateBinding.bind T
  have compact : ∀ _ : ℕ, PrecompactUnitaryFamily (∅ : Set (Unitary completedHilbert completedHilbert)) := by
    intro _ v
    rw [image_empty]
    exact isCompact_empty.totallyBounded
  obtain ⟨U,hU,_⟩ := newton_word_frame S cal (Z.regular Q) I B I I I
    (fun j => j+1) (fun _ => ∅) Nat.succ Nat.succ Nat.succ compact hm hh 1 Nat.one_pos hLayer
  refine ⟨N,τ,sched,T,I,U,hU,?_⟩
  intro _ P F
  refine ⟨hI,?_⟩
  have hPrefix : Radiation.RareReturnPrefixSquareFixation F (Real.sqrt (j/2)) := by
    intro v hv
    change I.map (B.map (I.map.symm (I.map (I.map v)))) = v
    rw [hI]
    exact (square T hv).2.2.2
  obtain ⟨rows,enclosed,both,confined⟩ := rowsAt T
  have both' : rows.Both I.map F.binding.map := by rw [hI]; exact both
  have bounds : NewtonPlacementBounds c ((finalLateMap F).trans F.placement.map) j := by
    have hMap : (finalLateMap F).trans F.placement.map = B.map := by
      change (((I.map.trans I.map).trans I.map.symm).trans B.map).trans I.map = B.map
      rw [hI]
      exact LinearIsometryEquiv.ext fun _ => rfl
    rw [hMap]
    exact binding T
  have hb : 0 < c.mass * r visible / 2 / 2 := by
    have := planck_pos c
    unfold r
    positivity
  obtain ⟨a,⟨ha,hle⟩,interval⟩ := square_interval c hj hb
  have fixes : ∀ X ∈ [I.map,I.map,I.map.symm,B.map,I.map,Q.map],
      ∀ v, boundedEnergy (base c) a v → X v = v := by
    intro X hX v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hI]; rfl
    · rw [hI]; rfl
    · rw [hI]; rfl
    · exact (square T (interval v hv)).2.2.2
    · rw [hI]; rfl
    · exact (word.bands.low v (boundedEnergy_mono hle hv)).1
  have probes : ProbeOrders c I.map := hI.symm ▸ probeOrders_identity c
  intro m k ps G p o w e
  let rad := S.bounds U hU
  obtain ⟨orders,_⟩ := newton_placement_orders D S word rad F rfl rfl bounds p o
  obtain ⟨selected,scattering⟩ := binding_selected collision S hAdj ordinary cal hU fitted Z Q I
    B I I I m k ps G D tail a ha fixes
  obtain ⟨relative,_,_,_,active⟩ := einstein word hd hd' rad hU cal I B I I I m k ps G
    orders hPrefix particle
  obtain ⟨sharp,lower,full⟩ := Radiation.radiation_of_binding_only D S trial hδ prices onsets late
    rotation word (radPrice word le_rfl le_rfl) T hU hσ cal m k ps G I hI (strips Q word.bands)
    hR tail.low hPrefix rows enclosed both'
  refine ⟨binding_readings S D F m k ps G orders selected scattering relative sharp lower,?_⟩
  intro steps
  have kick : rows.KickPlacement F := kickPlacement_identity (F := F) hI rows
  have motion := active steps.1
  have response := motion.2 (fun hs _ _ => (steps.2 hs).1)
  have dynamics := response probes rows enclosed kick (confined I hI)
  exact ⟨dynamics,full (fun hs _ => (steps.2 hs).2)⟩

end QG.Scalar.Dynamics.Einstein
