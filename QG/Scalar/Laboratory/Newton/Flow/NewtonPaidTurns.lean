import QG.Scalar.Fields.Newton.Cubic.NewtonArcOpening
import QG.Scalar.Fields.Newton.Cubic.NewtonOrderSupply
import QG.Scalar.Fields.Newton.Activation.NewtonRawPrice
import QG.Scalar.Integration.Experiments.RegisteredSlab
import QG.Scalar.Laboratory.Newton.Flow.NewtonGradientLow
import QG.Scalar.Laboratory.Newton.Shear.NewtonOrderTrials
import QG.Scalar.Laboratory.Newton.Flow.NewtonSolvedFlow

/-! The actual paid momentum opening and signed turns on the chosen trial. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH ScalarModel.Paths Witness Boson QG.Approximation Fields QG.Scalar.Integration
open Scattering Scattering.ParticleCalibration
open RegisteredSplitting RegisteredNearby RegisteredContinuation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3100000

/-- Choose the common cap before the trial. The actual signed rate pays the
momentum opening and all seven turn flights of the same registered slab. -/
theorem newton_paid_turns (c : Constants) :
    ∃ a₀ > (0:ℝ), ∀ {n : ℕ} (cube : WickVertexCubeFamily n), ∀ᶠ j₀ : ℕ in atTop,
    ∀ {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
      {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀)
      {visible : ℕ} {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a),
      0 < δ → S.blocks.a ≤ a₀ → (∀ᶠ j in atTop, b j ≤ j) →
      ∀ {E : ScheduleInputs} {cost : ℕ → ℝ},
      WindowTests E (newtonWindowCost cost (newtonSignedRate c C₀ ℓ S.blocks.a b))
        S.design.windows S.blocks.trialPower →
      ∀ {s : Schedule} {d : ℕ → ℝ},
      NewtonProfileArcs c s visible (fun j => S.design.windows.stage (r j))
        Y.K (Y.A true) (nearTest c S.design.g d) →
      NewtonMomentumColour c s visible (fun j => S.design.windows.stage (r j))
        Y.K (Y.A true) (nearTest c S.design.g d) ∧
      NewtonTrialFits D.e D.S D.δ (fun z _ t => z ≠ 0 →
        NewtonTurnFlight s visible (fun j => S.design.windows.stage (r j)) Y.K (Y.A true)
          (nearTest c S.design.g d) (lateShear c) (c.mass * S.blocks.a) (trial.stages.rows S.design)
          z (D.e.flow (energyData c z) t) t) := by
  obtain ⟨aMotion, haMotion, motion⟩ := newton_energy_motion c
  obtain ⟨aShell, haShell, shell⟩ := newton_gradient_shell c
  refine ⟨min 1 (min aMotion aShell), lt_min one_pos (lt_min haMotion haShell), ?_⟩
  intro n cube
  filter_upwards [newton_momentum_profiles c cube, newton_order_profiles_high c cube]
    with j₀ opening turns
  intro r₀ cap horizon D A S b ℓ C₀ trial visible η δ Z Y hδ small slow E cost windows s d arcs
  obtain ⟨ha, hCaps⟩ := le_min_iff.mp small
  obtain ⟨hMotion, hShell⟩ := le_min_iff.mp hCaps
  have hb : Tendsto b atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [trial.unbounded.eventually_ge_atTop (k : ℝ)] with j hj
    exact_mod_cast hj
  let rate := newtonSignedRate c C₀ ℓ S.blocks.a b
  have hpos := S.fit.region.a_pos
  refine ⟨(arcs.opening windows (opening Y hδ hpos rate)).colour, ?_⟩
  have paths := motion S.design trial.stages trial.bounds trial.controls trial.positive
    hMotion hb slow trial.width completedSectors rfl D.e D.S D.δ
  have hGradientShell : NewtonGradientShell S.design trial.stages :=
    shell S.design trial.stages trial.bounds trial.controls hShell hb trial.width
  have centres := newton_trial_centres S.design trial.stages trial.bounds trial.controls
    trial.positive ha trial.margin hb slow trial.width completedSectors rfl D.e D.S D.δ zero_lt_one
  have flows := newton_solved_flow S trial ha hb slow windows
    (C := newtonRawPrice c S.blocks.a b ℓ) (Eventually.of_forall fun _ => le_abs_self _)
    (newton_raw_rows c S.blocks.a b ℓ) hGradientShell D.e D.S D.δ paths
  have trials := newton_mixed_trials S trial arcs windows (turns Y hδ hpos rate 323 (by decide))
    (turns Y hδ hpos rate 322 (by decide)) (by norm_num) (by decide) (by decide) D.e D.S D.δ
  refine newton_signed_trials S trial ha slow D.e D.S D.δ (trials ?_)
  intro a q f V hCal
  filter_upwards [centres a q f V hCal, flows a q f V hCal] with y target solve
  intro hα ht z h hz he _
  obtain ⟨positive, compact, _⟩ := target hα ht z h hz he
  exact newton_signed_mixed_passage S trial windows (by decide) he positive compact
    (solve hα ht z h hz he)

end QG.Scalar.Laboratory
