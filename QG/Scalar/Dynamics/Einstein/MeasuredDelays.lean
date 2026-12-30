import QG.Scalar.Fields.Newton.Angular.HighShareReached
import QG.Scalar.Dynamics.Einstein.Transport.OrbitMeasuredObservation
import QG.Scalar.Dynamics.Einstein.Transport.OrbitReachedPrices
import QG.Scalar.Dynamics.Einstein.Transport.OrbitTransport
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitUnitDelay
import QG.Scalar.Dynamics.Einstein.Transport.OrbitActive
import QG.Scalar.Dynamics.Einstein.Opening.OpeningValues
import QG.Scalar.Dynamics.Radiation.LargeRadiationStage
import QG.Scalar.Dynamics.Einstein.MeasuredSteps

/-! II motion and response. Use the signed solution and its laboratory
image at unit strength and at shrinking strength on one measured cut. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Witness Boson QG.Approximation Fields
open QG.Scalar.Integration QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredContinuation
open Scattering Scattering.ParticleCalibration
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

set_option backward.isDefEq.respectTransparency false in
/-- Select the slab on a reference trial before both delays.
A single reached family contains the laboratory images of the
reference unit flight and the delayed shrinking flights. Each
comparison uses the actual delayed cut. -/
theorem eventually_measured_delays (c : Constants) :
    ∃ a₀ > (0:ℝ), a₀ ≤ openingScaleCap c ∧
    ∃ width : ℕ → ℝ, (∀ j : ℕ, (j:ℝ)+1 ≤ width j) ∧
    ∀ {n : ℕ} (cube : WickVertexCubeFamily n), ∀ᶠ j₀ : ℕ in atTop,
    ∀ {A : CollisionData} (S₀ : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ}
      (original : ChosenTrial S₀.fit completedSectors b widths C),
      S₀.blocks.a ≤ a₀ → (∀ᶠ j in atTop, b j ≤ j) →
      (∀ᶠ j in atTop, highConeFloor c j ≤ widths j) → HighTrialAngular S₀.design original.stages →
    ∃ r₁ > (0:ℝ), ∃ δ₁ > (0:ℝ), ∃ τ₁ > (0:ℝ),
    ∀ {r₀ cap horizon : ℝ} (D₀ : RegisteredSlab c r₀ cap horizon),
      r₀ ≤ r₁ → cap ≤ δ₁ → horizon ≤ τ₁ →
    ∀ (S : RadialRegistration.Selection c A)
      (trial : ChosenTrial S.fit completedSectors b widths C),
      OrbitBankAgreement S₀ original S trial → HighTrialAngular S.design trial.stages →
    ∀ {visible : ℕ} {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a), 0 < δ →
      ∀ {E : ScheduleInputs} {cost ℓ : ℕ → ℝ} {hℓ : ∀ j, 0 < ℓ j},
      (∀ j, width j ≤ ℓ j) →
      WindowTests E (newtonWindowCost cost
        (QG.Scalar.Integration.Marked.measuredRate c C widths (Radiation.broadThinJointCost widths
          (orbitCalibrationCost c hℓ)) S.blocks.a b))
        S.design.windows S.blocks.trialPower →
      TrialOnsets S.design.windows →
      (∀ᶠ t : ℝ in atTop, Radiation.rareReturn_scheduledClosing_stageThreshold
        (S.design.windows.stage t) ≤ t) →
      ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion →
    let D := newtonKickSlab D₀ S.fit.region.a_pos
    ∀ s : Schedule, ∃ space : ℕ → ℝ,
    ∀ {first : ℕ} {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
      (word : PhysicalWord S Y motion s first d d' shell), space ≤ d →
      ∀ {U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
        (rad : PhysicalRadialBounds S.low U), U.fit = S.fit →
      ∀ {σ : ℝ}, 0 < σ → 4*c.hbar ≤ σ^2 →
      ∀ (cal : Calibration c S.design.windows S.fit.region.carrierStart σ S.blocks.trialPower
          (einsteinTable c ℓ hℓ))
        {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
        (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert),
      F.radial = RadialRegistration.factor S.core rad → F.particle.map = cal.particle.map →
      MeasuredSteps word D F p (RadialRegistration.operating S.core o) := by
  obtain ⟨a,ha,active⟩ := orbit_unit_before_delays c
  obtain ⟨width,hw,observe⟩ := orbit_observation_before_delays c
  obtain ⟨δ₀,hδ₀,τ₀,hτ₀,hTransport⟩ := registered_orbit_transport c
  refine ⟨min (min a (openingScaleCap c)) (min (highFlightCap c) (Radiation.broadThinCap c)),
    lt_min (lt_min ha (openingScaleCap_pos c))
      (lt_min (high_flight_cap c).1 (Radiation.broadThinCap_pos c)),
    (min_le_left ..).trans (min_le_right ..),
    width, hw, ?_⟩
  intro n cube
  filter_upwards [orbit_reached_prices c cube] with j₀ turn
  intro A S₀ b widths C original hScale slow wide angular
  obtain ⟨hSmall,hPaid⟩ := le_min_iff.mp hScale
  have hSize := (le_min_iff.mp hSmall).1
  obtain ⟨flight,thin⟩ := le_min_iff.mp hPaid
  obtain ⟨r,hr,observation⟩ := observe S₀.blocks.a_pos (flight.trans (high_flight_cap c).2)
  obtain ⟨d,hd,t,ht,above⟩ := active S₀ original hSize flight wide angular
  refine ⟨r,hr,min δ₀ d,lt_min hδ₀ hd,min τ₀ t,lt_min hτ₀ ht,?_⟩
  intro r₀ cap horizon D₀ hRad hCap hTime S trial agree hAngular visible η δ Z Y hδ
    E cost ℓ hℓ hWidth windows onsets pay motion rotation D
  have hFlight := agree.scale.trans_le flight
  have hThin := agree.scale.trans_le thin
  obtain ⟨hRate,hPay,_⟩ := Radiation.radiation_stage_prices (price := orbitCalibrationCost c hℓ)
    (old := newtonSignedRate c C widths S.blocks.a b) trial.width slow windows
  let G := (high_solved_menu S₀ original flight wide angular).choose
  have hG := (high_solved_menu S₀ original flight wide angular).choose_spec.1
  let G' := (high_solved_menu S trial hFlight wide hAngular).choose
  have hG' := (high_solved_menu S trial hFlight wide hAngular).choose_spec.1
  obtain ⟨_,P',menu,image,prices⟩ := turn S Y hδ onsets rotation pay
    (fun n H => G n H ∪ G' n H) (fun n H h => (hG n H h).union (hG' n H h))
  have unitImage {L x y} (hx : P' L x) (hy : Radiation.BroadLabImage G L x y) : P' L y :=
    image hx (hy.mono fun _ hn H h => Or.inl (hn H h))
  have smallImage {L x y} (hx : P' L x) (hy : Radiation.BroadLabImage G' L x y) : P' L y :=
    image hx (hy.mono fun _ hn H h => Or.inr (hn H h))
  intro s
  obtain ⟨space,test⟩ := prices s
  refine ⟨space,?_⟩
  intro first d d' shell word hd U rad hU σ hσ hLarge cal axes m F p o hRadial hParticle
  unfold MeasuredSteps
  intro e f
  have hT : OrbitTransport e D.S :=
    hTransport D (le_min_iff.mp hCap).1 (le_min_iff.mp hTime).1 F p (RadialRegistration.operating S.core o)
  obtain ⟨forward,turns⟩ := test word hd
  have motionStep : OrbitActiveClock e f (lateShear c) completedSectors S.design.windows P' :=
    above S trial agree D (le_min_iff.mp hCap).2 (le_min_iff.mp hTime).2 F p o rad hU hRadial
      windows hRate onsets hPay hThin slow P' (fun hp hφ => menu.broad.comp hp hφ.tendsto_atTop) unitImage
  have obs : OrbitObservation e f (lateShear c) completedSectors P' :=
    observation S agree.scale trial onsets slow wide hWidth windows D (D.radius_le.trans hRad)
      F p o rad hU hRadial cal hσ hLarge hParticle P'
  have marked (V : Set History) (hV : Canonical.GoodFamily e V) :
      OrbitActiveSteps word e f completedSectors V :=
    ⟨P',menu.reach hV _,turns,motionStep,obs⟩
  refine ⟨fun V hV => ⟨hT,marked V hV⟩,?_⟩
  intro L x hs
  have reached := high_selected_reached S trial D F p o rad hU hRadial hFlight wide hAngular
    windows hRate onsets hPay hThin slow (P := P') smallImage hs hδ
  refine ⟨Radiation.BroadReachedPrices.response word menu.broad forward hs
    (Radiation.SharedResponseSteps.reached reached.1),?_⟩
  exact (high_selected_reached S trial D F p o rad hU hRadial hFlight wide hAngular
    windows hRate onsets hPay hThin slow (P := fun _ _ => True) (fun _ _ => trivial) hs hδ).2

end QG.Scalar.Dynamics.Einstein
