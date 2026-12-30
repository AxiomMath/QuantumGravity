import QG.Scalar.Fields.Newton.Evolution.HighFittedCover
import QG.Scalar.Fields.Newton.Evolution.HighInactiveObservation
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialMotion

/-! `sp:II:dy:gradient-share`. Solve the variation once across the whole signed interval.
The angular cut can change with both the stage and the date on the arc. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Witness Recognition QG.Approximation Scattering Canonical QG.Spectral
open QG.Scalar.Dynamics.Radiation QG.Scalar.Dynamics.Einstein
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Laboratory (newtonSignedValue)
open private high_arc_representative from QG.Scalar.Fields.Newton.Evolution.HighLiveTransfer
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3600000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {U : UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (bnd : PhysicalRadialBounds S.low U) (hU : U.fit = S.fit)
    (hr : F.radial = RadialRegistration.factor S.core bnd)
    (ha : S.blocks.a ≤ highFlightCap c)
    (wide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (onsets : TrialOnsets S.design.windows) (slow : ∀ᶠ j in atTop, bits j ≤ j)

local notation "ops" => RadialRegistration.operating S.core o
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Auto" => Unitary completedHilbert completedHilbert

include hU hr ha wide onsets slow

set_option backward.isDefEq.respectTransparency false in
/-- On the original sequence the same quadratic propagator gives
the broad-ball estimate, the joint corrections and the fitted tangent. -/
theorem high_fitted_motion {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {z g : ℕ → ℝ → Amp} {t : ℝ} (hs : SmallSignal L b)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (arc : BroadTrialArc S trial L b x B z g t)
    (tangent : BroadTrialTangent S trial L B z t) :
    let exit := fun n => toAmp c (z n t)
    let W (n : ℕ) : Auto := pulseRadialWait (D.factors F p ops) (L n*t)
    let cut (n : ℕ) : Auto :=
      ((pulseLabFrame (D.final F p ops) completedSectors (L n) (broadFrameLabel c L x n)).trans (W n)).trans
        (pulseLabFrame (D.final F p ops) completedSectors (L n) (broadFrameLabel c L exit n)).symm
    BroadMotion (D.final F p ops) completedSectors L (broadFrameLabel c L x)
      (broadFrameLabel c L exit) W ∧
    ∃ U₁ Q, HighExpansion c (uIcc 0 t) L z
        (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i)
        (fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) U₁ Q ∧
      ∃ V, BroadJointFlow Jc L t (-1/c.hbar) (fun n s => highFreeEnergy c + Q n s) V ∧
        FittedTangentAt completedSectors (fun n => V n 0 t) atTop ∧
      ∃ θ : ℕ → ℝ, BroadComparison (D.final F p ops) L cut (fun n => broadPhased (V n 0 t) (θ n)) ∧
        ForwardExpansion Jc L cut (fun n => broadPhased (V n 0 t) (θ n)) := by
  intro exit W cut
  let d₀ n := L n*xNorm 0 (toEnergy c (x n))^2
  have band : ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      let d := L n * xNorm 0 (z n s)^2
      (L n)^(99/100:ℝ)/4 ≤ d ∧ 0 < d₀ n ∧ d ∈ Icc (31/32*d₀ n) (33/32*d₀ n) ∧
        HighLive (c.mass*S.blocks.a) (d₀ n) (B n) := by
    filter_upwards [hs.1.eventually_gt_atTop 0,hLive,arc.path,hFloor] with n hl hn hp hf s _
    have hd₀ : 0 < d₀ n := (Real.rpow_pos_of_pos hl _).trans_le hf.2
    exact ⟨le_trans (by linarith only [hd₀,show L n^(99/100:ℝ) ≤ d₀ n from hf.2])
      (hp s).2.2.1,hd₀,(hp s).2.2,hn⟩
  let R₀ := RadialProduct.assemble S.low U bnd.mass bnd.above bnd.outside bnd.shift
    (f := RadialRegistration.factors F ops) (congrArg FactorMap.map hr)
  have flat : U.fit.flat = S.fit.flat := by rw [hU]
  have gain := rareReturn_registered_radial_lowerGain S bnd F hr p o
  have order := (QG.Scalar.Integration.registeredRadialProduct_power F p ops
    (rareReturnRegisteredRadial S bnd F hr p o) (gain.1 false) zero_le_one).1
  have hb := tendsto_nhds_of_tendsto_nhdsWithin hs.2
  have cover := high_arc_cover S trial (σ := S.core.fullSignedComparisonData)
    (pack := S.core.fullSignedPackets) R₀ rfl order ha wide onsets slow hs.1 hb
    hFloor hLive arc.entry arc.path
  obtain ⟨U₁,Q,h,tangent⟩ := tangent
  obtain ⟨V,hV,θ,price,joint,vac⟩ := high_arc_transfer_cover S trial
    (σ := S.core.fullSignedComparisonData) (pack := S.core.fullSignedPackets)
    (B := B) (d₀ := d₀) R₀ flat h hs.1 hb arc.entry
    (arc.path.mono fun _ hn s => And.intro (hn s).1 (hn s).2.1)
    arc.equation band (fun ε hε => (cover ε hε).mono fun _ hn s _ => hn s) arc.continuous
  have start : (fun n => broadLabel c (L n) (z n) 0) =ᶠ[atTop] broadFrameLabel c L x := by
    filter_upwards [arc.initial] with n hn
    rw [broadLabel,broadFrameLabel,hn]
  have last : (fun n => broadLabel c (L n) (z n) t) =ᶠ[atTop] broadFrameLabel c L exit := by
    refine .of_forall fun n => ?_
    simp only [broadLabel,broadFrameLabel,exit,high_arc_representative]
  have frames : ∀ᶠ n in atTop, ∀ w,
      (((pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (z n) 0)).trans
        (W n)).trans (pulseLabFrame (base c) completedSectors (L n)
          (broadLabel c (L n) (z n) t)).symm) w = cut n w := by
    filter_upwards [start,last] with n hn he w
    rw [hn,he]
    rfl
  have comparison := price.congr frames (Eventually.of_forall fun _ _ => rfl)
  have physical : BroadComparison (D.final F p ops) L cut (fun n => broadPhased (V n 0 t) (θ n)) :=
    ⟨comparison.graph,comparison.price⟩
  have fit := tangent V hV
  refine ⟨⟨⟨_,physical⟩,(vac fit).congr start last (.of_forall fun _ _ => rfl)⟩,
    U₁,Q,h,V,hV,fit,θ,physical,?_⟩
  intro w hw a ha
  obtain ⟨v,hv,err⟩ := joint w hw a ha
  refine ⟨v,hv,?_⟩
  filter_upwards [frames,err] with n eq hn
  rw [← eq]
  exact hn

end QG.Scalar.Fields
