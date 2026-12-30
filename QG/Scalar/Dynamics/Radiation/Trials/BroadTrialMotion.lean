import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialArc
import QG.Scalar.Fields.Newton.Activation.HighSelectedTransfer

/-! Use a tangent on the physical expansion of the chosen bank. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open Scattering.RadialRegistration (base before)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

open private high_arc_representative from QG.Scalar.Fields.Newton.Evolution.HighLiveTransfer

local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Auto" => Unitary completedHilbert completedHilbert

/-- The expansion chosen from the signed rows must carry the physical
tangent on its quadratic evolution. -/
def BroadTrialTangent (L : ℕ → ℝ) (B : ℕ → Finset ℕ) (y : ℕ → ℝ → Amp) (t : ℝ) : Prop :=
  ∃ U₁ Q, HighExpansion c (uIcc 0 t) L y
        (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i)
        (fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) U₁ Q ∧
    ∀ V : ℕ → ℝ → ℝ → Auto, BroadJointFlow Jc L t (-1/c.hbar)
      (fun n s => highFreeEnergy c + Q n s) V →
        FittedTangentAt completedSectors (fun n => V n 0 t) atTop

open Witness QG.Approximation Canonical Einstein
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)

variable {U : UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (bnd : PhysicalRadialBounds S.low U) (hU : U.fit = S.fit)
    (hr : F.radial = RadialRegistration.factor S.core bnd)
    {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {y g : ℕ → ℝ → Amp} {t : ℝ}

local notation "ops" => RadialRegistration.operating S.core o

private theorem broad_trial_radial {σ : Comparison completedHilbert} {pack : Packets (before c σ)}
    {f : Factors (before c σ)} (R₀ : RadialProduct.Data pack A f)
    (hFlat : R₀.upper.fit.flat = S.fit.flat) (hs : SmallSignal L b)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (arc : BroadTrialArc S trial L b x B y g t)
    (tangent : BroadTrialTangent S trial L B y t)
    (hGap : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, ‖L n • flux (y n q)‖ + 2*(L n)^(9/10:ℝ) ≤
      L n*xNorm 0 (y n q)^2 + L n *
        (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c (y n q)) (L n) i)) :
    BroadMotion (base c) completedSectors L (broadFrameLabel c L x)
      (broadFrameLabel c L (fun n => toAmp c (y n t)))
      (fun n => pulseRadialWait (x := before c σ) f (L n*t)) := by
  obtain ⟨U₁,Q,h,hT⟩ := tangent
  let d₀ n := L n*xNorm 0 (toEnergy c (x n))^2
  have hBand : ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      let d := L n * xNorm 0 (y n s)^2
      (L n)^(99/100:ℝ)/4 ≤ d ∧ 0 < d₀ n ∧ d ∈ Icc (31/32*d₀ n) (33/32*d₀ n) ∧
        HighLive (c.mass*S.blocks.a) (d₀ n) (B n) := by
    filter_upwards [hs.1.eventually_gt_atTop 0,hLive,arc.path,hFloor] with n hl hn hp hf s _
    have hd₀ : 0 < d₀ n := (Real.rpow_pos_of_pos hl _).trans_le hf.2
    exact ⟨le_trans (by linarith only [hd₀,show L n^(99/100:ℝ) ≤ d₀ n from hf.2])
      (hp s).2.2.1,hd₀,(hp s).2.2,hn⟩
  have hy := arc.path.mono fun n hn s => And.intro (hn s).1 (hn s).2.1
  have hb := tendsto_nhds_of_tendsto_nhdsWithin hs.2
  obtain ⟨V,hV,θ,hPrice,_,hVac⟩ := high_arc_transfer S trial
    (B := B) (d₀ := d₀)
    R₀ hFlat h hs.1 hb arc.entry hy arc.equation hBand hGap arc.continuous
  let z := fun n => toAmp c (y n t)
  let W (n : ℕ) : Auto := pulseRadialWait (x := before c σ) f (L n*t)
  have hStart : (fun n => broadLabel c (L n) (y n) 0) =ᶠ[atTop] broadFrameLabel c L x := by
    filter_upwards [arc.initial] with n hn
    rw [broadLabel,broadFrameLabel,hn]
  have hEnd : (fun n => broadLabel c (L n) (y n) t) =ᶠ[atTop] broadFrameLabel c L z := by
    refine .of_forall fun n => ?_
    change L n • toAmp c (y n t) = L n • toAmp c (toEnergy c (toAmp c (y n t)))
    rw [high_arc_representative]
  have hRaw : BroadTransfer (base c) completedSectors L (fun n => broadLabel c (L n) (y n) 0)
      (fun n => broadLabel c (L n) (y n) t) W := ⟨_,hPrice⟩
  exact ⟨hRaw.congr hStart hEnd (.of_forall fun _ _ => rfl),
    (hVac (hT V hV)).congr hStart hEnd (.of_forall fun _ _ => rfl)⟩

include hU hr

set_option backward.isDefEq.respectTransparency false in
/-- Transport both leading and vacuum comparisons at the registered
input and output frames, using the same signed solution. -/
theorem broad_trial_motion (hs : SmallSignal L b)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (arc : BroadTrialArc S trial L b x B y g t)
    (tangent : BroadTrialTangent S trial L B y t)
    (hGap : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, ‖L n • flux (y n q)‖ + 2*(L n)^(9/10:ℝ) ≤
      L n*xNorm 0 (y n q)^2 + L n *
        (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c (y n q)) (L n) i)) :
    BroadMotion (D.final F p ops) completedSectors L (broadFrameLabel c L x)
      (broadFrameLabel c L (fun n => toAmp c (y n t)))
      (fun n => pulseRadialWait (D.factors F p ops) (L n*t)) := by
  let R₀ := RadialProduct.assemble S.low U bnd.mass bnd.above bnd.outside bnd.shift
    (f := RadialRegistration.factors F ops) (congrArg FactorMap.map hr)
  have hFlat : U.fit.flat = S.fit.flat := by rw [hU]
  obtain ⟨⟨M,hM⟩,hV⟩ := broad_trial_radial S trial
    (σ := S.core.fullSignedComparisonData) (pack := S.core.fullSignedPackets)
    R₀ hFlat hs hFloor hLive arc tangent hGap
  exact ⟨⟨M,hM.graph,hM.price⟩,hV⟩

end QG.Scalar.Dynamics.Radiation
