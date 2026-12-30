import QG.Scalar.Fields.Newton.Profiles.NewtonSelectedRays
import QG.Scalar.Laboratory.Newton.Flow.NewtonPaidTurns
import QG.Scalar.Laboratory.Newton.Flow.NewtonWordValue
import QG.Scalar.Laboratory.Paths.PathHalfSelected

/-! The physical Newton readings and Theorem 7 on every compatible extension of the
selected word. The only two tests on the registered product are the cut orders and fixation
of the low square. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH ScalarModel.Paths Witness Boson QG.Approximation Fields QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration
open RegisteredSplitting RegisteredNearby RegisteredContinuation

open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3100000

/-- Keep the actual generator estimate and the seven terminal readings
on the same field as the calibrated path experiment. -/
structure NewtonPathReadings {c : Constants} {x : Realized c}
    (w : Field x) (e : Canonical.Background x) (S : Sectors x.H) : Prop where
  upper : PathUpperCore x
  momentum : MomentumValue w S
  terminal : ∀ a q f V, calibrationData a q f V → NewtonCalibrationTerminalRMS w e a q f V
  entangled : Canonical.Entanglement w c.G

/-- The opening and two signed turns are chosen before the distances,
both physical frames, the cut and its operating data. In particular
the energy and phase limits refer to the same calibration. -/
theorem newton_physical_entanglement (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {n : ℕ} (cube : WickVertexCubeFamily n),
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
    ∀ {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
      {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀)
      {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a),
      0 ≤ η → 0 < δ → S.blocks.a ≤ a₀ → (∀ᶠ j in atTop, b j ≤ j) →
      ∀ {E : ScheduleInputs} {cost : ℕ → ℝ},
      WindowTests E (newtonWindowCost cost (newtonSignedRate c C₀ ℓ S.blocks.a b))
        S.design.windows S.blocks.trialPower →
      ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion → ∀ s : Schedule,
    ∀ᶠ first : ℕ in atTop,
      ∀ {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
        (word : PhysicalWord S Y motion s first d d' shell),
      NewtonProfileArcs c s visible (fun j => S.design.windows.stage (r j))
        Y.K (Y.A true) (nearTest c S.design.g d) →
      ∀ {σ : ℝ} {T : Table c}
        (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower T)
        {U : Canonical.UpperClock.Data S.design
          (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
        (bnd : PhysicalRadialBounds S.low U), U.fit = S.fit →
      ∀ (F : FactorFamily (elementaryBoundary c)),
        F.particle = cal.particle →
        F.radial = RadialRegistration.factor S.core bnd →
        F.regular = Z.regular (outerWord word.U₀ word.Ug word.Sa word.Ss word.R) →
      ∀ {axes : WeightedAxes} {m : ℕ → ℕ}
        (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert),
        RegisteredCutOrders (D.final F p o) →
        NewtonLowSquare (D.factors F p o) completedSectors
          (Barriers.threshold c (D.e.bound * D.e.small)) →
        U.fit.flat = trial.trial.joint ∧
        NewtonPathReadings (D.field F p o) (D.background F p o) completedSectors := by
  obtain ⟨a₀,ha₀,paid⟩ := newton_paid_turns c
  refine ⟨a₀,ha₀,?_⟩
  intro n cube
  filter_upwards [newton_selected_rays c] with visible readings
  filter_upwards [paid cube] with j₀ useTurns
  intro r₀ cap horizon D A S b ℓ C₀ trial η δ Z Y hη hδ small slow E cost windows motion rotation s
  filter_upwards [readings D S trial Y rotation s] with first atWord
  intro d d' shell word arcs σ T cal U bnd hU F hp hr hz axes m p o orders low
  obtain ⟨colour,turns⟩ := useTurns D S trial Y hδ small slow windows arcs
  have rays := atWord word bnd hU F hr hz p o orders low turns
  have value := newton_word_value D S trial Y word colour bnd hU F hr hz p o orders low
  let w := D.field F p o
  let e := D.background F p o
  have hf := newton_slab_assigned D F p o
  have measurements := newton_calibration_of_limits w
    (fun a q f V h => newton_calibration_timing_of_terminal_rms w e h (rays a q f V h))
    (fun a _ _ _ h => value.mean hf (lateShear c) whiteBasis rfl a h.1)
    (fun a q f _ _ => newton_charge_of_ray_bills
      (newton_direct_ray_bill hf orders w (lateShear c) completedSectors whiteBasis rfl) a q f)
  let Q := outerWord word.U₀ word.Ug word.Sa word.Ss word.R
  have hB := half_pos (mul_pos (mass_pos c) (radialDyad_pos visible))
  have upper : PathUpperCore (D.final F p o) :=
    pathUpperCore_selected_forward Q (le_max_left 1 _) word.bands.affine (half_pos hB)
      (fun v hv => (word.bands.low v hv).1) S cal bnd Z (by decide) hη F p o hp hr hz
      (orders.forward (1/2) (by norm_num)) (Barriers.threshold_pos c _) low
  have gates := gateLimits_of_registered_value hf orders w completedSectors (lateShear c)
    whiteBasis rfl upper value.paths
  exact ⟨by rw [hU,trial.resolution],upper,value,rays,entanglement_of_gateLimits measurements gates⟩

end QG.Scalar.Laboratory
