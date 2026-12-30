import QG.Scalar.Fields.Newton.Readings.HighArcTransfer
import QG.Scalar.Fields.Newton.Readings.HighArcMargin
import QG.Scalar.Fields.Newton.Evolution.HighLiveJet
import QG.Scalar.Dynamics.Radiation.Trials.BroadHistory

/-! The radial letter at its exact incident and exit labels, for either sign. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering Canonical.CellRegion
open Scattering.RadialRegistration (base before)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
open QG.Scalar.Laboratory (newtonSignedValue)
open Canonical

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2600000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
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
    {σ : Comparison completedHilbert} {pack : Packets (before c σ)} {F : Factors (before c σ)}
    (R₀ : RadialProduct.Data pack A F) (hFlat : R₀.upper.fit.flat = S.fit.flat)
    {t : ℝ} {D : ℕ → ℝ → Amp}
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
      (fun f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) q (D n q))

local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Auto" => Unitary completedHilbert completedHilbert

private theorem high_arc_representative (c : Constants) (v : Amp) :
    toAmp c (toEnergy c (toAmp c v)) = toAmp c v := by
  funext k
  let d := Real.sqrt (c.hbar * ‖k‖)
  change d⁻¹ • (d • (d⁻¹ • v k)) = d⁻¹ • v k
  by_cases hd : d = 0
  · simp [hd]
  rw [inv_smul_smul₀ hd]

include windows hRate hW hL hb hx hFloor hLive R₀ hFlat hEntry hPath hContinuous hInitialAE hd

/-- Use the fitted path and the two dyads chosen at the entrance.
No choice of solution of the quadratic equation is needed in the input. -/
theorem high_live_transfer_ae
    (hGap : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, ‖L n • flux (y n q)‖ + 2*(L n)^(9/10:ℝ) ≤
      L n*xNorm 0 (y n q)^2 + L n *
        (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c (y n q)) (L n) i)) :
    let z := fun n => toAmp c (y n t)
    let W (n : ℕ) : Auto := pulseRadialWait (x := before c σ) F (L n*t)
    let cut (n : ℕ) : Auto :=
      ((pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n)).trans (W n)).trans
        (pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L z n)).symm
    BroadTransfer (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L z) W ∧
      ∃ U Q, HighExpansion c (uIcc 0 t) L y
        (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i)
        (fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) U Q ∧
      ∃ V, BroadJointFlow Jc L t (-1/c.hbar) (fun n s => highFreeEnergy c + Q n s) V ∧
      ∃ θ : ℕ → ℝ, BroadComparison (base c) L cut (fun n => broadPhased (V n 0 t) (θ n)) ∧
        QG.Scalar.Dynamics.Einstein.ForwardExpansion Jc L cut (fun n => broadPhased (V n 0 t) (θ n)) ∧
        (FittedTangentAt completedSectors (fun n => V n 0 t) atTop →
          BroadMotion (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L z) W) := by
  intro z W cut
  obtain ⟨U,Q,_,_,h⟩ := high_live_path S trial windows hRate hW hL hb hx hFloor hLive
    (I := uIcc 0 t) isCompact_uIcc nonempty_uIcc hEntry hPath hContinuous
  let d₀ n := L n*xNorm 0 (toEnergy c (x n))^2
  have hBand : ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      let d := L n * xNorm 0 (y n s)^2
      (L n)^(99/100:ℝ)/4 ≤ d ∧ 0 < d₀ n ∧ d ∈ Icc (31/32*d₀ n) (33/32*d₀ n) ∧
        HighLive (c.mass*S.blocks.a) (d₀ n) (B n) := by
    filter_upwards [hL.eventually_gt_atTop 0,hLive,hPath,hFloor] with n hl hn hp hf s _
    have hd₀ : 0 < d₀ n := (Real.rpow_pos_of_pos hl _).trans_le hf.2
    refine ⟨?_,hd₀,(hp s).2.2,hn⟩
    exact le_trans (by linarith only [hd₀,show L n^(99/100:ℝ) ≤ d₀ n from hf.2]) (hp s).2.2.1
  have hy := hPath.mono fun n hn s => And.intro (hn s).1 (hn s).2.1
  obtain ⟨V,hV,θ,hPrice,hExpansion,hVac⟩ :=
    high_arc_transfer S trial R₀ hFlat h hL hb hEntry hy hd hBand hGap hContinuous
  have hStart : ∀ᶠ n in atTop,
      pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (y n) 0) =
      pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) := by
    have hx' := (hx.labels hL hb S.design.windows).1.smooth
    filter_upwards [hInitialAE,hx',hy] with n hn hx₀ hyn
    have he : toAmp c (y n 0) =ᵐ[volume] toAmp c (toEnergy c (x n)) := by
      filter_upwards [hn] with k hk
      simp only [toAmp,weightedAmp,hk]
    exact congrArg (fun G : Auto => G.trans ((base c).F.scaling (L n)))
      (completedSectors.displacement_congr (line_valid (hyn 0).2 (L n))
        (line_valid hx₀.2 (L n)) (he.const_smul (L n)))
  have hEnd : ∀ᶠ n in atTop,
      pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (y n) t) =
      pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L z n) := by
    refine .of_forall fun n => ?_
    simp only [broadLabel,broadFrameLabel,z,high_arc_representative]
  have he : ∀ᶠ n in atTop, ∀ v, (((pulseLabFrame (base c) completedSectors (L n)
      (broadLabel c (L n) (y n) 0)).trans (W n)).trans
      (pulseLabFrame (base c) completedSectors (L n) (broadLabel c (L n) (y n) t)).symm) v =
      cut n v := by
    filter_upwards [hStart,hEnd] with n h₀ ht v
    dsimp only [cut]
    rw [h₀,ht]
    rfl
  have hPrice' := hPrice.congr he (Eventually.of_forall fun _ _ => rfl)
  refine ⟨⟨_,hPrice'⟩,U,Q,h,V,hV,θ,hPrice',?_,fun hT =>
    (show BroadMotion (base c) completedSectors L _ _ W from
      ⟨⟨_,hPrice⟩,hVac hT⟩).frames hStart hEnd⟩
  intro v hv a ha
  obtain ⟨w,hw,hErr⟩ := hExpansion v hv a ha
  refine ⟨w,hw,?_⟩
  filter_upwards [hStart,hEnd,hErr] with n h₀ ht he'
  dsimp only [cut]
  rw [← h₀,← ht]
  exact he'

omit hInitialAE
include hInitial

/-- Specialization to an exact choice of the entrance representative. -/
theorem high_live_transfer
    (hGap : ∀ᶠ n in atTop, ∀ q ∈ uIcc 0 t, ‖L n • flux (y n q)‖ + 2*(L n)^(9/10:ℝ) ≤
      L n*xNorm 0 (y n q)^2 + L n *
        (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c (y n q)) (L n) i)) :
    let z := fun n => toAmp c (y n t)
    let W (n : ℕ) : Auto := pulseRadialWait (x := before c σ) F (L n*t)
    let cut (n : ℕ) : Auto :=
      ((pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n)).trans (W n)).trans
        (pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L z n)).symm
    BroadTransfer (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L z) W ∧
      ∃ U Q, HighExpansion c (uIcc 0 t) L y
        (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i)
        (fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) U Q ∧
      ∃ V, BroadJointFlow Jc L t (-1/c.hbar) (fun n s => highFreeEnergy c + Q n s) V ∧
      ∃ θ : ℕ → ℝ, BroadComparison (base c) L cut (fun n => broadPhased (V n 0 t) (θ n)) ∧
        QG.Scalar.Dynamics.Einstein.ForwardExpansion Jc L cut (fun n => broadPhased (V n 0 t) (θ n)) ∧
        (FittedTangentAt completedSectors (fun n => V n 0 t) atTop →
          BroadMotion (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L z) W) :=
  high_live_transfer_ae S trial windows hRate hW hL hb hx hFloor hLive R₀ hFlat hEntry
    hPath hContinuous (hInitial.mono fun _ hn => EventuallyEq.of_eq hn) hd hGap

/-- On a relatively separated path the physical signed clock pays
the full margin throughout the flight. -/
theorem high_separated_transfer (ha : S.blocks.a ≤ 1) (hslow : ∀ᶠ j in atTop, bits j ≤ j)
    (hDefect : ∀ᶠ n in atTop, ∀ s ∈ uIcc 0 t,
      xNorm 0 (y n s)^2/100000 ≤ xNorm 0 (y n s)^2 - ‖flux (y n s)‖) :
    let z := fun n => toAmp c (y n t)
    let W (n : ℕ) : Auto := pulseRadialWait (x := before c σ) F (L n*t)
    let cut (n : ℕ) : Auto :=
      ((pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n)).trans (W n)).trans
        (pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L z n)).symm
    BroadTransfer (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L z) W ∧
      ∃ U Q, HighExpansion c (uIcc 0 t) L y
        (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i)
        (fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) U Q ∧
      ∃ V, BroadJointFlow Jc L t (-1/c.hbar) (fun n s => highFreeEnergy c + Q n s) V ∧
      ∃ θ : ℕ → ℝ, BroadComparison (base c) L cut (fun n => broadPhased (V n 0 t) (θ n)) ∧
        QG.Scalar.Dynamics.Einstein.ForwardExpansion Jc L cut (fun n => broadPhased (V n 0 t) (θ n)) ∧
        (FittedTangentAt completedSectors (fun n => V n 0 t) atTop →
          BroadMotion (base c) completedSectors L (broadFrameLabel c L x) (broadFrameLabel c L z) W) :=
  high_live_transfer S trial windows hRate hW hL hb hx hFloor hLive R₀ hFlat hEntry
    hPath hContinuous hInitial hd
    (high_arc_margin S trial hW ha hslow hL hb hFloor hLive hEntry hPath hDefect)

end QG.Scalar.Fields
