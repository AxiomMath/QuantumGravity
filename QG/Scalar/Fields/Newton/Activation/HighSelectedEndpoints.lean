import QG.Scalar.Fields.Newton.Activation.HighClosingCover
import QG.Scalar.Fields.Newton.Evolution.HighSolvedMenu
import QG.Scalar.Fields.Newton.Angular.HighShareWait
import QG.Scalar.Fields.Returns.Laws.ClosingReturnWave
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicShell
import QG.Scalar.Fields.Newton.Activation.NewtonSelectedRadial
import QG.Scalar.Dynamics.Einstein.Response.ResponseHighStep
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseClassicalLimit

/-! `sp:II:dy:gradient-share` and `sp:II:ball-control`. Fix the laboratory extension before
the cuts. For every signed duration the two pulse tests and both motion estimates have the
same reached exit. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Scalar.Laboratory
open QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Witness QG.Approximation Canonical QG.Spectral
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open Scattering.RadialRegistration (base)
open private high_live_energy_tendsto from QG.Scalar.Fields.Newton.Evolution.HighLiveCurve

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

local notation "Auto" => Unitary completedHilbert completedHilbert

/-- The signed estimates on one operated field. The label is fixed
before evaluating either coefficient against the scheduled splitting.
The comparison on the ball and the expansion on joint columns have
one phase. -/
def HighSignedEndpoints {c : Constants} (W : Canonical.RadialDelay.Windows) (δ a : ℝ)
    (G : ℕ → Set RealFrameAmbient → Set RealFrameAmbient)
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert) (L b : ℕ → ℝ) : Prop :=
  let f := D.factors F p o
  BroadShareObservation (D.background F p o) W δ a f completedSectors L b
    (fun x => ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage W (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e) ∧
  ∀ {x v : ℕ → Amp} {u : Amp}, ResponseShareJet c W δ a L b x u v →
    (∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage W (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e) → ∀ t : ℝ,
  ∃ exit : ℕ → Amp, BroadLabImage G L x exit ∧
    MiddleInput (fun n => (b n)^2) (fun n => exit n - freeFlight t (x n)) ∧
    BroadMotion (D.final F p o) completedSectors L (broadFrameLabel c L x)
      (broadFrameLabel c L exit) (fun n => pulseRadialWait f (L n*t)) ∧
    (let cut (n : ℕ) : Auto :=
      ((pulseLabFrame (D.final F p o) completedSectors (L n) (broadFrameLabel c L x n)).trans
        (pulseRadialWait f (L n*t))).trans
        (pulseLabFrame (D.final F p o) completedSectors (L n) (broadFrameLabel c L exit n)).symm
     ∃ (T : ℕ → Auto) (θ : ℕ → ℝ), FittedTangentAt completedSectors T atTop ∧
      BroadComparison (D.final F p o) L cut (fun n => broadPhased (T n) (θ n)) ∧
      ForwardExpansion (completedSectors.jointEnergy c.hbar 1) L cut
        (fun n => broadPhased (T n) (θ n))) ∧
    ResponseHighWait (X := base c) D.e W δ a f completedSectors L b (fun w => w = exit) x u t ∧
    BroadActiveWait D.e (lateShear c) W δ a f completedSectors L b (fun w => w = exit) x u t ∧
    ∀ {N j₀ : ℕ} {η : ℝ} {C : WickVertexCubeFamily N}
      (Z : QG.Scalar.Integration.RegisteredSplitting.Choice c C 25 η j₀ W),
    ResponseShareWait C Z.window W δ a f completedSectors L b (fun w => w = exit) x u t ∧
    (BroadShareExpansion c W δ a L b x u v →
      BroadShareWait C Z.window W δ a f completedSectors L b (fun w => w = exit) x u t)

set_option backward.isDefEq.respectTransparency false in
/-- The weighted response carries the full b² increment, the physical
transfer and its corrected vacuum on the original sequence. For an
annular first label use its return wave on exactly that exit. The
closing observation uses the same signed Hamiltonian on all high entries. -/
theorem high_selected_endpoints {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A) {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ}
    (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (wide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (angular : HighTrialAngular S.design trial.stages)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (pay : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (onsets : TrialOnsets S.design.windows)
    (edge : ∀ᶠ j in atTop, broadThinCost bits ℓ j ≤ |rate j|)
    (thin : S.blocks.a ≤ broadThinCap c) (slow : ∀ᶠ j in atTop, bits j ≤ j) :
    let G := (high_solved_menu S trial ha wide angular).choose
    (∀ n H, TotallyBounded H → TotallyBounded (G n H)) ∧
    ∀ {U : UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
      {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
      {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
      (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
      (bnd : PhysicalRadialBounds S.low U), U.fit = S.fit →
      F.radial = RadialRegistration.factor S.core bnd →
    ∀ {L b : ℕ → ℝ} {δ : ℝ}, SmallSignal L b → 0 < δ →
      HighSignedEndpoints S.design.windows δ S.blocks.a G D F p
        (RadialRegistration.operating S.core o) L b := by
  intro G
  have menu := high_solved_menu S trial ha wide angular
  refine ⟨menu.choose_spec.1,?_⟩
  intro U r₀ cap horizon D axes m F p o bnd hU hr L b δ hs hδ
  let ops := RadialRegistration.operating S.core o
  unfold HighSignedEndpoints
  intro f
  constructor
  · intro s x v closing floor hx fit
    obtain ⟨r,hw⟩ := returnWave_of_closing (D.background F p ops) s closing
    obtain ⟨B,live⟩ := broad_trial_bank S trial (x := x) hs.1 floor
    have estimate := high_selected_trial_estimate S trial ha wide angular onsets
    obtain ⟨g,ray,price,time⟩ := high_closing_cover S trial D F p o bnd hU hr
      windows pay onsets estimate hs hx.entry floor live ha wide slow hw fit
    exact ⟨g,broadTrialEnergy S trial,ray,price,time⟩
  intro x v u hx floor t
  obtain ⟨B,live⟩ := broad_trial_bank S trial (x := x) hs.1 floor
  have hd := tendsto_nhds_of_tendsto_nhdsWithin hs.2
  obtain ⟨y,z,grad,valid,arc⟩ := high_selected_arcs S trial ha wide angular hs.1
    hd hx.entry floor live t
  obtain ⟨middle,motion,comparison,response,active⟩ :=
    high_solved_wait_all S trial D F p o bnd hU hr ha wide angular windows pay onsets edge
      thin slow hs hδ hx floor live valid arc
  refine ⟨fun n => toAmp c (z n t),?_,middle,motion,comparison,response,active,?_⟩
  · obtain ⟨γ,hγ,enter⟩ := menu.choose_spec.2
    have unit := orbit_bounded_input (high_orbit_entry
      (hd.abs.eventually_le_const (by simp)) hx.entry)
    have small := ((high_live_energy_tendsto c hx.entry.input hd 6).const_mul
      (1+(|t|+1))).eventually_le_const (by simpa only [mul_zero] using hγ : (1+(|t|+1))*0 < γ)
    exact enter (s := fun _ => t) (p := fun n => toAmp c (z n t))
      hs.1 unit (abs_nonneg t) (floor.mono fun _ hn => hn.2) live arc small
      (.of_forall fun _ => ⟨le_rfl,rfl⟩)
  intro N j₀ η C Z
  have coeff : PulseCoefficientLimit (x := base c) D.e Z.window completedSectors
      (newtonCubicContact C Z.window) (lateShear c) :=
    pulseCoefficientLimit (newtonSelectedPackets S D F p o) rfl Z.scheduled
      (newton_cubic_contacts C Z.window) (D.background F p ops)
  exact ⟨response.share Z.scheduled coeff hδ S.blocks.a_pos hs hx,
    fun h => broad_active_wait hs hδ S.blocks.a_pos coeff h t active⟩

end QG.Scalar.Fields
