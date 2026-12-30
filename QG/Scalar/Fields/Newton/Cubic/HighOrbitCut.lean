import QG.Scalar.Fields.Newton.Cubic.HighMovingFlight
import QG.Scalar.Fields.Newton.Cubic.HighOrbitFloor
import QG.Scalar.Fields.Newton.Readings.HighScreenFlow
import QG.Scalar.Fields.Newton.Activation.HighSelectedTransfer
import QG.Scalar.Dynamics.Einstein.Rotations.RotationProduct

/-! Signed cut expansion for an active particle orbit at moving dates. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Witness QG.Approximation Scattering Canonical
open Scattering.RadialRegistration (base)
open QG.Scalar.Dynamics.Einstein
open private high_arc_representative from QG.Scalar.Fields.Newton.Evolution.HighLiveTransfer
open private flight_eq_lab_wait from QG.Scalar.Fields.Newton.Cubic.HighMovingFlight
open private particleFlight_lab from QG.Scalar.Dynamics.Einstein.Transport.OrbitFlightVacuum
open private cut_expansion_congr from QG.Scalar.Dynamics.Einstein.Rotations.RotationProduct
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
    {L : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ} {y : ℕ → ℝ → Amp}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hW : TrialOnsets S.design.windows) (hL : Tendsto L atTop atTop)
    (hx : BroadEntry c L (fun _ => 1) x)
    (hHigh : OrbitActiveRange c S.design.windows L x)
    (hCap : ∀ᶠ n in atTop, xNorm 0 (toEnergy c (x n))^2 ≤ 2)
    (hSmall : ∀ᶠ n in atTop, ∀ s, xNorm 2 (y n s) ≤ Real.sqrt (c.mass*S.blocks.a)/4)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    {t : ℝ} {g : ℕ → ℝ → Amp}
    (hEntry : ∀ s : ℕ → ℝ, BroadEntry c L (fun _ => 1) (fun n => toAmp c (y n (s n))))
    (hPath : ∀ᶠ n in atTop, ∀ s,
      SmoothEnergy (y n s) ∧ Amplitude (toAmp c (y n s)) ∧
        L n*xNorm 0 (y n s)^2 ∈ Icc (31/32*(L n*xNorm 0 (toEnergy c (x n))^2))
          (33/32*(L n*xNorm 0 (toEnergy c (x n))^2)))
    (hContinuous : ∀ᶠ n in atTop,
      Continuous (fun s => ampLp (toAmp c (y n s))) ∧
        ∀ p, Continuous (fun s => ampLp (weightAmp (labelWeight p) (toAmp c (y n s)))))
    (hInitial : ∀ᶠ n in atTop, y n 0 =ᵐ[volume] toEnergy c (x n))
    (hd : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, HighArcAt c (L n) (y n)
      (fun f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) q (g n q))

local notation "ops" => RadialRegistration.operating S.core o
local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Auto" => Unitary completedHilbert completedHilbert

include hU hr windows hRate hW hL hx hHigh hCap hSmall hLive hEntry hPath hContinuous hInitial hd

/-- The clock, phase and leading evolution are common to every date.
The cut uses the installed particle frames and the implemented tangent
of the displaced Hessian. No tangent or propagator is supplied as input. -/
theorem high_orbit_cut
    (hGap : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, ‖L n • flux (y n q)‖ + 2*(L n)^(9/10:ℝ) ≤
      L n*xNorm 0 (y n q)^2 + L n *
        (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c (y n q)) (L n) i)) :
    ∃ U₁ Q, HighExpansion c (uIcc 0 t) L y
        (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i)
        (fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) U₁ Q ∧
      (∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t, HighSecond c (toAmp c (y n s))
        (fun f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) (Q n s)) ∧
      ∃ V, BroadJointFlow Jc L t (-1/c.hbar) (fun n s => highFreeEnergy c + Q n s) V ∧
        ∀ s : ℕ → ℝ, (∀ n, s n ∈ uIcc 0 t) →
        let z := fun n => toAmp c (y n (s n))
        BroadEntry c L (fun _ => 1) z ∧ ∃ R : ℕ → Tangent,
          CutExpansion completedSectors c.hbar L
            (fun n => particleFlight (D.factors F p ops) completedSectors (L n) (s n)
              (toEnergy c (x n)) (toEnergy c (z n))) R ∧
          ∀ᶠ n in atTop, ∃ H : HighScreenFlow c (s n)
            (fun q => highFreeEnergy c + Q n q) (V n 0 (s n)), R n = H.tangent := by
  classical
  let R₀ := RadialProduct.assemble S.low U bnd.mass bnd.above bnd.outside bnd.shift
    (f := RadialRegistration.factors F ops) (congrArg FactorMap.map hr)
  have hFlat : U.fit.flat = S.fit.flat := by rw [hU]
  have hFloor := high_orbit_floor hW hL hHigh
  have hb : ∀ᶠ _ : ℕ in atTop, |(1:ℝ)| ≤ 1 := .of_forall fun _ => abs_one.le
  obtain ⟨U₁,Q,hVar,hSecond,h⟩ := high_orbit_path S trial windows hRate hW hL hFloor hLive
    (b := fun _ => 1) (I := uIcc 0 t) hb hCap hSmall isCompact_uIcc nonempty_uIcc
    hEntry hPath hContinuous
  let d₀ n := L n*xNorm 0 (toEnergy c (x n))^2
  have hBand : ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      let d := L n * xNorm 0 (y n s)^2
      (L n)^(99/100:ℝ)/4 ≤ d ∧ 0 < d₀ n ∧ d ∈ Icc (31/32*d₀ n) (33/32*d₀ n) ∧
        HighLive (c.mass*S.blocks.a) (d₀ n) (B n) := by
    filter_upwards [hL.eventually_gt_atTop 0,hLive,hPath,hFloor] with n hl hn hp hf s _
    have hd₀ : 0 < d₀ n := (Real.rpow_pos_of_pos hl _).trans_le hf.2
    refine ⟨?_,hd₀,(hp s).2.2,hn⟩
    exact le_trans (by linarith only [hd₀,show L n^(99/100:ℝ) ≤ d₀ n from hf.2]) (hp s).2.2.1
  have hy := hPath.mono fun _ hn s => And.intro (hn s).1 (hn s).2.1
  obtain ⟨V,θ,hV,hZero,_,hVariation⟩ := high_arc_evolution S trial
    (σ := S.core.fullSignedComparisonData) (pack := S.core.fullSignedPackets)
    (b := fun _ => 1) R₀ hFlat h hL hb hEntry hy hd hBand hGap hContinuous
  refine ⟨U₁,Q,h,hSecond,V,hV,?_⟩
  intro s hs z
  let Screen (n : ℕ) := HighScreenFlow c (s n)
    (fun q => highFreeEnergy c + Q n q) (V n 0 (s n))
  let R (n : ℕ) := if h : Nonempty (Screen n) then
    (Classical.choice h).tangent else Geometry.tangentId
  have hScreen : ∀ᶠ n in atTop, ∃ H : Screen n, R n = H.tangent := by
    filter_upwards [high_screen_flow hVar hV] with n hn
    have hN : Nonempty (Screen n) := hn _ (hs n)
    exact ⟨Classical.choice hN,dite_eq_left hN⟩
  have hR : ∀ᶠ n in atTop, ImplementsCut completedSectors (V n 0 (s n)) (R n) := by
    filter_upwards [hScreen] with n hn
    obtain ⟨H,he⟩ := hn
    rw [he]
    exact H.implements
  obtain ⟨R',he,hFlight⟩ := high_moving_flight
    (c := c) (σ := S.core.fullSignedComparisonData) (y := y) (θ := θ)
    (RadialRegistration.factors F ops) hL hs hV hZero hVariation hR
  refine ⟨hEntry s,R',cut_expansion_congr hFlight ?_,?_⟩
  · have hx' := (orbit_entry_labels S.design.windows hL hx).2.1.smooth
    filter_upwards [hInitial,hx',hy] with n hi hxn hyn v
    have hEq : toAmp c (y n 0) =ᵐ[volume] toAmp c (toEnergy c (x n)) := by
      filter_upwards [hi] with k hk
      simp only [toAmp,weightedAmp,hk]
    have hDisp := completedSectors.displacement_congr
      (line_valid (hyn 0).2 (L n)) (line_valid hxn.2 (L n)) (hEq.const_smul (L n))
    refine (flight_eq_lab_wait (c := c) (σ := S.core.fullSignedComparisonData)
      (RadialRegistration.factors F ops) (L n) (s n) (y n 0) (y n (s n)) v).trans ?_
    let frame := pulseLabFrame (D.final F p ops) completedSectors (L n)
      (L n • toAmp c (toEnergy c (z n)))
    have hLab := particleFlight_lab (f := D.factors F p ops) (S := completedSectors)
      rfl (L n) (s n) (toEnergy c (x n)) (toEnergy c (z n)) v
    refine Eq.trans ?_ ((congrArg (fun w => frame.symm w) hLab.symm).trans
      (frame.symm_apply_apply _))
    dsimp only [frame,z]
    rw [high_arc_representative]
    exact congrArg (fun G : Auto =>
      (pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n (s n)))).symm
        (pulseRadialWait (D.factors F p ops) (L n * s n)
          ((G.trans ((base c).F.scaling (L n))) v))) hDisp
  · filter_upwards [he,hScreen] with n hen hn
    exact hn.imp fun _ hEq => hen.trans hEq

end QG.Scalar.Fields
