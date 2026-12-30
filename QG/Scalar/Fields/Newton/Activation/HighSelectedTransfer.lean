import QG.Scalar.Fields.Newton.Evolution.HighLiveTransfer
import QG.Scalar.Fields.Newton.Activation.NewtonSelectedRadial

/-! Signed comparison and joint-column expansion in the installed radial frames. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Witness QG.Approximation Scattering Canonical
open Scattering.RadialRegistration (base)
open QG.Scalar.Dynamics.Einstein
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost newtonSignedValue)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {U : UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (bnd : PhysicalRadialBounds S.low U) (hU : U.fit = S.fit)
    (hr : F.radial = RadialRegistration.factor S.core bnd)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    {L : ℕ → ℝ} {b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ} {y : ℕ → ℝ → Amp}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hW : TrialOnsets S.design.windows) (hL : Tendsto L atTop atTop)
    (hb : Tendsto b atTop (𝓝 0)) (hx : BroadEntry c L b x)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    {t : ℝ} {g : ℕ → ℝ → Amp}
    (hEntry : ∀ s : ℕ → ℝ, BroadEntry c L b (fun n => toAmp c (y n (s n))))
    (hPath : ∀ᶠ n in atTop, ∀ s,
      SmoothEnergy (y n s) ∧ Amplitude (toAmp c (y n s)) ∧
        L n*xNorm 0 (y n s)^2 ∈ Icc (31/32*(L n*xNorm 0 (toEnergy c (x n))^2))
          (33/32*(L n*xNorm 0 (toEnergy c (x n))^2)))
    (hContinuous : ∀ᶠ n in atTop,
      Continuous (fun s => ampLp (toAmp c (y n s))) ∧
        ∀ p, Continuous (fun s => ampLp (weightAmp (labelWeight p) (toAmp c (y n s)))))
    (hInitial : ∀ᶠ n in atTop, y n 0 = toEnergy c (x n))
    (hInitialAE : ∀ᶠ n in atTop, y n 0 =ᵐ[volume] toEnergy c (x n))
    (hd : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, HighArcAt c (L n) (y n)
      (fun f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) q (g n q))

local notation "ops" => RadialRegistration.operating S.core o
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Auto" => Unitary completedHilbert completedHilbert

include hU hr windows hRate hW hL hb hx hFloor hLive hEntry hPath hContinuous hInitialAE hd

/-- The selected letter has the same leading map in the free graph
comparison and in every joint correction. The fitted path furnishes
the outgoing entry and the physical time is signed. -/
theorem high_selected_transfer_ae
    (hGap : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, ‖L n • flux (y n q)‖ + 2*(L n)^(9/10:ℝ) ≤
      L n*xNorm 0 (y n q)^2 + L n *
        (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c (y n q)) (L n) i)) :
    let z := fun n => toAmp c (y n t)
    let W (n : ℕ) : Auto := pulseRadialWait (D.factors F p ops) (L n*t)
    let cut (n : ℕ) : Auto :=
      ((pulseLabFrame (D.final F p ops) completedSectors (L n) (broadFrameLabel c L x n)).trans (W n)).trans
        (pulseLabFrame (D.final F p ops) completedSectors (L n) (broadFrameLabel c L z n)).symm
    BroadEntry c L b z ∧
    BroadTransfer (D.final F p ops) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L z) W ∧
      ∃ U₁ Q, HighExpansion c (uIcc 0 t) L y
        (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i)
        (fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) U₁ Q ∧
      ∃ V, BroadJointFlow Jc L t (-1/c.hbar) (fun n s => highFreeEnergy c + Q n s) V ∧
      ∃ θ : ℕ → ℝ, BroadComparison (D.final F p ops) L cut (fun n => broadPhased (V n 0 t) (θ n)) ∧
        QG.Scalar.Dynamics.Einstein.ForwardExpansion Jc L cut (fun n => broadPhased (V n 0 t) (θ n)) ∧
        (FittedTangentAt completedSectors (fun n => V n 0 t) atTop →
          BroadMotion (D.final F p ops) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L z) W) := by
  let R₀ := RadialProduct.assemble S.low U bnd.mass bnd.above bnd.outside bnd.shift
    (f := RadialRegistration.factors F ops) (congrArg FactorMap.map hr)
  have hFlat : U.fit.flat = S.fit.flat := by rw [hU]
  obtain ⟨⟨M,hM⟩,U₁,Q,h,V,hV,θ,hB,hJoint,hVac⟩ :=
    high_live_transfer_ae S trial windows hRate hW hL hb hx hFloor hLive
      (σ := S.core.fullSignedComparisonData) (pack := S.core.fullSignedPackets)
      R₀ hFlat hEntry hPath hContinuous hInitialAE hd hGap
  refine ⟨hEntry (fun _ => t),⟨M,hM.graph,hM.price⟩,U₁,Q,h,V,hV,θ,⟨hB.graph,hB.price⟩,hJoint,?_⟩
  exact fun hT => ⟨⟨M,hM.graph,hM.price⟩,(hVac hT).2⟩

omit hInitialAE
include hInitial

/-- Specialization to an exact choice of the entrance representative. -/
theorem high_selected_transfer
    (hGap : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, ‖L n • flux (y n q)‖ + 2*(L n)^(9/10:ℝ) ≤
      L n*xNorm 0 (y n q)^2 + L n *
        (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c (y n q)) (L n) i)) :
    let z := fun n => toAmp c (y n t)
    let W (n : ℕ) : Auto := pulseRadialWait (D.factors F p ops) (L n*t)
    let cut (n : ℕ) : Auto :=
      ((pulseLabFrame (D.final F p ops) completedSectors (L n) (broadFrameLabel c L x n)).trans (W n)).trans
        (pulseLabFrame (D.final F p ops) completedSectors (L n) (broadFrameLabel c L z n)).symm
    BroadEntry c L b z ∧
    BroadTransfer (D.final F p ops) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L z) W ∧
      ∃ U₁ Q, HighExpansion c (uIcc 0 t) L y
        (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i)
        (fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) U₁ Q ∧
      ∃ V, BroadJointFlow Jc L t (-1/c.hbar) (fun n s => highFreeEnergy c + Q n s) V ∧
      ∃ θ : ℕ → ℝ, BroadComparison (D.final F p ops) L cut (fun n => broadPhased (V n 0 t) (θ n)) ∧
        QG.Scalar.Dynamics.Einstein.ForwardExpansion Jc L cut (fun n => broadPhased (V n 0 t) (θ n)) ∧
        (FittedTangentAt completedSectors (fun n => V n 0 t) atTop →
          BroadMotion (D.final F p ops) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L z) W) :=
  high_selected_transfer_ae S trial D F p o bnd hU hr windows hRate hW hL hb hx hFloor hLive
    hEntry hPath hContinuous (hInitial.mono fun _ hn => EventuallyEq.of_eq hn) hd hGap

/-- A relative cone gap on the selected orbit suffices for the full
comparison and the all-orders expansion. -/
theorem high_selected_separated (ha : S.blocks.a ≤ 1) (hslow : ∀ᶠ j in atTop, bits j ≤ j)
    (hDefect : ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      xNorm 0 (y n s)^2/100000 ≤ xNorm 0 (y n s)^2 - ‖flux (y n s)‖) :
    let z := fun n => toAmp c (y n t)
    let W (n : ℕ) : Auto := pulseRadialWait (D.factors F p ops) (L n*t)
    let cut (n : ℕ) : Auto :=
      ((pulseLabFrame (D.final F p ops) completedSectors (L n) (broadFrameLabel c L x n)).trans (W n)).trans
        (pulseLabFrame (D.final F p ops) completedSectors (L n) (broadFrameLabel c L z n)).symm
    BroadEntry c L b z ∧
    BroadTransfer (D.final F p ops) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L z) W ∧
      ∃ U₁ Q, HighExpansion c (uIcc 0 t) L y
        (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i)
        (fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) U₁ Q ∧
      ∃ V, BroadJointFlow Jc L t (-1/c.hbar) (fun n s => highFreeEnergy c + Q n s) V ∧
      ∃ θ : ℕ → ℝ, BroadComparison (D.final F p ops) L cut (fun n => broadPhased (V n 0 t) (θ n)) ∧
        QG.Scalar.Dynamics.Einstein.ForwardExpansion Jc L cut (fun n => broadPhased (V n 0 t) (θ n)) ∧
        (FittedTangentAt completedSectors (fun n => V n 0 t) atTop →
          BroadMotion (D.final F p ops) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L z) W) :=
  high_selected_transfer S trial D F p o bnd hU hr windows hRate hW hL hb hx hFloor hLive
    hEntry hPath hContinuous hInitial hd
    (high_arc_margin S trial hW ha hslow hL hb hFloor hLive hEntry hPath hDefect)

end QG.Scalar.Fields
