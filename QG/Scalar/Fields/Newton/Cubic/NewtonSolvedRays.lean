import QG.Scalar.Fields.Newton.Cubic.NewtonMarkedTurns
import QG.Scalar.Fields.Newton.Activation.NewtonRawPrice
import QG.Scalar.Fields.Newton.Profiles.NewtonSelectedRays
import QG.Scalar.Laboratory.Newton.Flow.NewtonSolvedFlow

/-! Apply the solved signed trajectories to the seven RMS readings and
the marked measurement on the same field. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH ScalarModel.Paths Witness Boson QG.Approximation QG.Scalar.Integration QG.Scalar.Laboratory
open Scattering Scattering.ParticleCalibration
open RegisteredSplitting RegisteredNearby RegisteredContinuation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3700000

/-- Choose the cap before the reserve. The windows use the price of
the six actual jets. One pair of signed turns supplies both the full
terminal readings and the measurement on the installed experiment. -/
theorem newton_solved_rays (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {n : ℕ} (cube : WickVertexCubeFamily n),
    ∀ᶠ visible : ℕ in atTop, ∀ᶠ j₀ : ℕ in atTop,
    ∀ {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
      {A : CollisionData} {ρ : ℝ} (collision : SmoothMixedCollision c A ρ)
      (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
      {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀)
      {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a),
      0 < δ → S.blocks.a ≤ a₀ → (∀ᶠ j in atTop, b j ≤ j) →
      ∀ {E : ScheduleInputs} {cost : ℕ → ℝ},
      WindowTests E (newtonWindowCost cost (newtonSignedRate c C₀ ℓ S.blocks.a b))
        S.design.windows S.blocks.trialPower →
      ∀ {motion : Bool → NewtonLocalGroup c}, NewtonLocalRotation Z motion → ∀ s : Schedule,
    ∀ᶠ first : ℕ in atTop, ∀ {d d' : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
      (word : PhysicalWord S Y motion s first d d' shell),
      NewtonProfileArcs c s visible (fun j => S.design.windows.stage (r j))
        Y.K (Y.A true) (nearTest c S.design.g d) →
      ∀ {U : Canonical.UpperClock.Data S.design
        (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
      (bnd : PhysicalRadialBounds S.low U), U.fit = S.fit →
      ∀ (F : FactorFamily (elementaryBoundary c)), F.radial = RadialRegistration.factor S.core bnd →
      F.regular = Z.regular (outerWord word.U₀ word.Ug word.Sa word.Ss word.R) →
      ∀ {axes : WeightedAxes} {m : ℕ → ℕ} (p : CutPlan F.finalLaws axes m)
      (o : OperatingData completedHilbert), RegisteredCutOrders (D.final F p o) →
      Marked.NewtonAt D collision S trial Y s d F p o →
      let w := D.field F p o
      (∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ B : Reset l r c, Canonical.Gate.GateLimit w B) ∧
      (NewtonGradientShell S.design trial.stages →
        (∀ a q f V, calibrationData a q f V →
          NewtonCalibrationTerminalRMS w (D.background F p o) a q f V) ∧
        MeasuredG w c.G ∧ Canonical.signedTensor w ∧ Canonical.Entanglement w c.G) := by
  obtain ⟨a₀,ha₀,motion⟩ := newton_energy_motion c
  refine ⟨min 1 a₀,lt_min one_pos ha₀,?_⟩
  intro n cube
  filter_upwards [newton_selected_rays c] with visible reading
  filter_upwards [newton_momentum_profiles c cube,newton_order_profiles_high c cube]
    with j₀ opening turns
  intro r₀ cap horizon D A ρ collision S b ℓ C₀ trial η δ Z Y hδ small slow E cost windows
    localGroup rotation s
  obtain ⟨ha,hCap⟩ := le_min_iff.mp small
  have hb : Tendsto b atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [trial.unbounded.eventually_ge_atTop (k:ℝ)] with j hj
    exact_mod_cast hj
  let rate := newtonSignedRate c C₀ ℓ S.blocks.a b
  have hpos := S.fit.region.a_pos
  have paths := motion S.design trial.stages trial.bounds trial.controls trial.positive
    hCap hb slow trial.width completedSectors rfl D.e D.S D.δ
  have centres := newton_trial_centres S.design trial.stages trial.bounds trial.controls
    trial.positive ha trial.margin hb slow trial.width completedSectors rfl D.e D.S D.δ zero_lt_one
  filter_upwards [reading D S trial Y rotation s] with first atWord
  intro d d' shell word arcs U bnd hU F hF hReg axes m p o ho installed
  obtain ⟨gates,finish⟩ := installed.2.2.2 (arcs.opening windows (opening Y hδ hpos rate)).colour
  refine ⟨gates,?_⟩
  intro infrared
  have flows := newton_solved_flow S trial ha hb slow windows
    (C := newtonRawPrice c S.blocks.a b ℓ) (Eventually.of_forall fun _ => le_abs_self _)
    (newton_raw_rows c S.blocks.a b ℓ) infrared D.e D.S D.δ paths
  have trials := newton_mixed_trials S trial arcs windows (turns Y hδ hpos rate 323 (by decide))
    (turns Y hδ hpos rate 322 (by decide)) (by norm_num) (by decide) (by decide) D.e D.S D.δ
  have flights := newton_signed_trials S trial ha slow D.e D.S D.δ (trials (by
    intro a q f V hCal
    filter_upwards [centres a q f V hCal,flows a q f V hCal] with y target solve
    intro hα ht z h hz he _
    obtain ⟨positive,compact,_⟩ := target hα ht z h hz he
    exact newton_signed_mixed_passage S trial windows (by decide) he positive compact
      (solve hα ht z h hz he)))
  exact ⟨atWord word bnd hU F hF hReg p o ho installed.1 flights,finish flights⟩

end QG.Scalar.Fields
