import QG.Scalar.Fields.Newton.Cubic.NewtonArcOpening
import QG.Scalar.Fields.Newton.Cubic.NewtonOrderSupply
import QG.Scalar.Integration.Experiments.RegisteredAppliedReadings
import QG.Scalar.Laboratory.Newton.Shear.NewtonOrderTrials

/-! Use the two physical colour motions on the chosen clock and take the same high label
bound through all seven middle passages. -/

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
set_option maxHeartbeats 2400000

/-- Once the physical word has been installed, the gate limits use only
the two forward profiles. For Newton and entanglement the remaining
estimate concerns the middle of each signed trial on that same fit. -/
theorem newton_marked_turns {n : ℕ} (c : Constants) (cube : WickVertexCubeFamily n) :
    ∀ᶠ j₀ : ℕ in atTop,
    ∀ {r₀ cap horizon : ℝ} (D : RegisteredSlab c r₀ cap horizon)
      {A : CollisionData} {ρ : ℝ} (collision : SmoothMixedCollision c A ρ)
      (S : RadialRegistration.Selection c (adjusted A collision.adjustment))
      {b : ℕ → ℕ} {widths : ℕ → ℝ} {C : ℝ} (trial : ChosenTrial S.fit completedSectors b widths C)
      {visible : ℕ} {η δ : ℝ} {Z : RegisteredSplitting.Choice c cube 25 η j₀ S.design.windows}
      (Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a),
      0 < δ → S.blocks.a ≤ 1 → (∀ᶠ j in atTop, b j ≤ j) →
      ∀ {E : ScheduleInputs} {cost rate : ℕ → ℝ},
      WindowTests E (newtonWindowCost cost rate) S.design.windows S.blocks.trialPower →
      ∀ {s : Schedule} {d : ℕ → ℝ},
      NewtonProfileArcs c s visible (fun j => S.design.windows.stage (r j))
        Y.K (Y.A true) (nearTest c S.design.g d) →
      ∀ {F : FactorFamily (elementaryBoundary c)} {axes : WeightedAxes} {m : ℕ → ℕ}
        {p : CutPlan F.finalLaws axes m} {o : OperatingData completedHilbert},
        Marked.NewtonAt D collision S trial Y s d F p o →
        let w := D.field F p o
        (∀ l : Layout, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ B : Reset l r c, Canonical.Gate.GateLimit w B) ∧
        (NewtonTrialFits D.e D.S D.δ (fun z _ t => z ≠ 0 →
          NewtonOrderPassage S trial 320 321 z (D.e.flow (energyData c z) t) t
            (newtonTrialCentres D.e z t)) →
          MeasuredG w c.G ∧ Canonical.signedTensor w ∧ Canonical.Entanglement w c.G) := by
  filter_upwards [newton_momentum_profiles c cube, newton_order_profiles c cube]
    with j₀ momentum supply
  intro r₀ cap horizon D A ρ collision S b widths C trial visible η δ Z Y hδ ha slow
    E cost rate windows s d arcs F axes m p o installed
  have hpos := S.fit.region.a_pos
  obtain ⟨gates,finish⟩ := installed.profiles ha slow
    (fun input => (arcs.opening windows input).colour) (momentum Y hδ hpos rate)
  refine ⟨gates,fun paths => finish ?_⟩
  exact newton_order_trials S trial arcs windows (supply Y hδ hpos rate)
    (by norm_num) (by decide) D.e D.S D.δ paths

end QG.Scalar.Fields
