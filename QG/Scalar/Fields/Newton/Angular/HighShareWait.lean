import QG.Scalar.Fields.Newton.Angular.HighShareSolved
import QG.Scalar.Fields.Newton.Evolution.HighSolvedMotion
import QG.Scalar.Fields.Newton.Angular.HighFittedMotion
import QG.Scalar.Dynamics.Radiation.Trials.BroadResponseClamped
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadResponseExit

/-! The signed high wait on the physical bank. The rotating-frame
coefficient, the fitted tangent and the infrared price all use the
exit of the same solution. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Dynamics.Radiation QG.Scalar.Dynamics.Einstein
open Witness QG.Approximation Canonical QG.Spectral
open Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open Scattering.RadialRegistration (base)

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
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hW : TrialOnsets S.design.windows)
    (hPay : ∀ᶠ j in atTop, broadThinCost bits ℓ j ≤ |rate j|)
    (hCap : S.blocks.a ≤ broadThinCap c)
    (hSlow : ∀ᶠ j in atTop, bits j ≤ j)

local notation "ops" => RadialRegistration.operating S.core o

local notation "Jc" => completedSectors.jointEnergy c.hbar 1
local notation "Auto" => Unitary completedHilbert completedHilbert

include ha hWide hAngular hW

/-- Only the physical transfer depends on how the radial graph is
obtained. Both coefficient computations use the same solved arc. -/
private theorem high_wait_of_motion {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ} {t : ℝ}
    {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    {u : Amp} {v : ℕ → Amp} {δ : ℝ} (hs : SmallSignal L b) (hδ : 0 < δ)
    (hx : ResponseShareJet c S.design.windows δ S.blocks.a L b x u v)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hValid : ∀ n s, Amplitude (toAmp c (z n s)) ∧
        ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c (z n s))))
    (hArc : ∀ᶠ n in atTop, ∃ hl : 0 < L n,
      HighSolvedArc S trial hl (B n) (x n) |t| (y n) (z n) (grad n))
    (arc : BroadTrialArc S trial L b x B z
      (fun n s => newtonSignedLabel c (grad n (z n s) - z n s)) t)
    (tangent : BroadTrialTangent S trial L B z t)
    (hMotion : BroadMotion (D.final F p ops) completedSectors L (broadFrameLabel c L x)
      (broadFrameLabel c L (fun n => toAmp c (z n t)))
      (fun n => pulseRadialWait (D.factors F p ops) (L n*t))) :
    let exit := fun n => toAmp c (z n t)
    ResponseHighWait (X := base c) D.e S.design.windows δ S.blocks.a (D.factors F p ops)
      completedSectors L b (fun w => w = exit) x u t ∧
    BroadActiveWait D.e (lateShear c) S.design.windows δ S.blocks.a (D.factors F p ops)
      completedSectors L b (fun w => w = exit) x u t := by
  intro exit
  have hG := high_selected_trial_estimate S trial ha hWide hAngular hW
  let V (n : ℕ) : ↥freeSpace → ℝ := if hl : 0 < L n then highBank S trial hl (B n) else 0
  have hGrad : ∀ᶠ n in atTop, ∀ s, X 2 (grad n (y n s)) ∧
      newtonPoint (grad n (y n s)) =
        newtonPoint (y n s) + newtonGradient (V n) (newtonPoint (y n s)) := by
    filter_upwards [hArc] with n h s
    obtain ⟨hl,h⟩ := h
    dsimp only [V]
    rw [dite_eq_left hl]
    exact ⟨(h.gradient s).1 2,(h.gradient s).2⟩
  have hResponse := broad_response_clamped S trial D.e hs hδ hG hx hFloor hLive arc tangent
    (hArc.mono fun _ h => h.choose_spec.solution) (hArc.mono fun _ h => h.choose_spec.agree)
    hGrad (fun φ hφ s _ => high_solved_gradient S trial ha hWide hAngular hW hs hx.entry
      hFloor hLive hArc hδ φ hφ s)
  have price := high_solved_share_cost S trial ha hWide hAngular hs hx.entry.input (abs_nonneg t)
    (hFloor.mono fun _ hn => hn.2) hLive hValid hArc δ t le_rfl
  have hExit := arc.entry (fun _ => t)
  refine ⟨⟨exit,rfl,hExit.intervals,hMotion.1,price,hResponse⟩,?_⟩
  obtain ⟨_,_,hExpansion,_⟩ := id tangent
  obtain ⟨hF,_,hEnd,_,hDeriv,hBounds⟩ :=
    broad_arc_dynamics S trial hs hG hFloor hLive arc hExpansion
  have hb : ∀ᶠ n in atTop, b n ≠ 0 := hs.2.eventually self_mem_nhdsWithin
  obtain ⟨hAmp,hEnergy⟩ := broad_arc_normalized hb hF hEnd hDeriv hBounds
  intro label hAnn hLabel response hReturn
  refine ⟨exit,rfl,hExit.intervals,hMotion,price,?_⟩
  let increment n := ((b n)^2)⁻¹ • (exit n - freeFlight t (x n))
  let α n := 1 - broadShare S.design.windows δ S.blocks.a (L n) (b n)
  let drift n := freeFlight t (broadFreeDrift (lateShear c) (L n) u) -
    broadFreeDrift (lateShear c) (L n) (freeFlight t u)
  have hSource : coordinates 0 (toEnergy c response) = responseFlightSource (X := base c) D.e u t := by
    simpa only [responseFlightSource, energyData, hLabel] using
      closingPulse_returnWave_actual_gradient (x := base c) D.e t label hAnn hReturn
  have hα : ∀ᶠ n in atTop, |α n| ≤ 1 := Eventually.of_forall fun n => by
    have hShare := broad_share_unit S.design.windows δ S.blocks.a (L n) (b n)
    dsimp only [α]
    rw [abs_of_nonneg (sub_nonneg.mpr hShare.2)]
    exact sub_le_self _ hShare.1
  have hDrift : MiddleInput (fun _ => 1) drift :=
    broad_drift_weight (lateShear c) L t (hLabel ▸ hAnn)
  have hInput := broad_input_smul price (fun n => ((b n)^2)⁻¹)
  have hSmooth : ∀ᶠ n in atTop, Amplitude (increment n) ∧ SmoothEnergy (toEnergy c (increment n)) :=
    Eventually.of_forall fun n =>
      ⟨hInput.valid n, fun m => (newton_energy_label c m (hInput.valid n) (hInput.weighted n (m + 1))).1⟩
  have hCoord : Tendsto (fun n => coordinates 0 (toEnergy c (increment n)) -
      α n • (coordinates 0 (toEnergy c response) - coordinates 0 (toEnergy c (drift n)))) atTop (𝓝 0) := by
    simpa only [increment, exit, α, drift, responseDriftPart, hSource] using hResponse
  exact broad_coefficient_drift hReturn.1 hReturn.2.1 hα hDrift hSmooth hAmp hEnergy hCoord

include hU hr windows hRate hPay hCap hSlow

/-- Both signed applications on the prescribed solved endpoint.
Both witnesses retain that endpoint for any weighted entrance in the response jet. -/
theorem high_solved_wait_all {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ} {t : ℝ}
    {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    {u : Amp} {v : ℕ → Amp} {δ : ℝ} (hs : SmallSignal L b) (hδ : 0 < δ)
    (hx : ResponseShareJet c S.design.windows δ S.blocks.a L b x u v)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hValid : ∀ n s, Amplitude (toAmp c (z n s)) ∧
        ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c (z n s))))
    (hArc : ∀ᶠ n in atTop, ∃ hl : 0 < L n,
      HighSolvedArc S trial hl (B n) (x n) |t| (y n) (z n) (grad n)) :
    let exit := fun n => toAmp c (z n t)
    let W (n : ℕ) : Auto := pulseRadialWait (D.factors F p ops) (L n*t)
    let cut (n : ℕ) : Auto :=
      ((pulseLabFrame (D.final F p ops) completedSectors (L n) (broadFrameLabel c L x n)).trans (W n)).trans
        (pulseLabFrame (D.final F p ops) completedSectors (L n) (broadFrameLabel c L exit n)).symm
    MiddleInput (fun n => (b n)^2) (fun n => exit n - freeFlight t (x n)) ∧
    BroadMotion (D.final F p ops) completedSectors L (broadFrameLabel c L x)
      (broadFrameLabel c L exit) W ∧
    (∃ (T : ℕ → Auto) (θ : ℕ → ℝ), FittedTangentAt completedSectors T atTop ∧
      BroadComparison (D.final F p ops) L cut (fun n => broadPhased (T n) (θ n)) ∧
      ForwardExpansion Jc L cut (fun n => broadPhased (T n) (θ n))) ∧
    ResponseHighWait (X := base c) D.e S.design.windows δ S.blocks.a (D.factors F p ops)
      completedSectors L b (fun w => w = exit) x u t ∧
    BroadActiveWait D.e (lateShear c) S.design.windows δ S.blocks.a (D.factors F p ops)
      completedSectors L b (fun w => w = exit) x u t := by
  intro exit W cut
  obtain ⟨arc,tangent⟩ := high_solved_broad S trial ha hWide hAngular windows hRate hW
    hPay hCap hs hx.entry hFloor hLive hValid hArc
  obtain ⟨hMotion,_,_,_,V₀,_,hTangent,θ,comparison,joint⟩ :=
    high_fitted_motion S trial D F p o bnd hU hr ha hWide hW hSlow hs hFloor hLive arc tangent
  refine ⟨?_,hMotion,⟨fun n => V₀ n 0 t,θ,hTangent,comparison,joint⟩,
    high_wait_of_motion S trial D F p o ha hWide hAngular hW hs hδ hx hFloor hLive hValid hArc
      arc tangent hMotion⟩
  refine high_solved_increment S trial ha hWide hAngular hs hx.entry.input (abs_nonneg t)
    (hFloor.mono fun _ hn => hn.2) hLive hValid hArc (s := fun _ => t) (q := fun _ => t) ?_
  filter_upwards [hArc] with n hn
  obtain ⟨_,h⟩ := hn
  exact ⟨(lt_add_one _).le,h.agree t le_rfl⟩

/-- Specialization to the strictly separated incident range. -/
theorem high_solved_wait {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ} {t : ℝ}
    {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    {u : Amp} {v : ℕ → Amp} {δ : ℝ} (hs : SmallSignal L b) (hδ : 0 < δ)
    (hx : ResponseShareJet c S.design.windows δ S.blocks.a L b x u v)
    (hRange : BroadTrialRange c S.design.windows L x)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hValid : ∀ n s, Amplitude (toAmp c (z n s)) ∧
        ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c (z n s))))
    (hArc : ∀ᶠ n in atTop, ∃ hl : 0 < L n,
      HighSolvedArc S trial hl (B n) (x n) |t| (y n) (z n) (grad n)) :
    ResponseHighWait (X := base c) D.e S.design.windows δ S.blocks.a (D.factors F p ops)
      completedSectors L b (fun w => w = fun n => toAmp c (z n t)) x u t ∧
    BroadActiveWait D.e (lateShear c) S.design.windows δ S.blocks.a (D.factors F p ops)
      completedSectors L b (fun w => w = fun n => toAmp c (z n t)) x u t := by
  have hFloor := hRange.mono fun _ hn => And.intro hn.1 hn.2.1
  obtain ⟨arc,tangent⟩ := high_solved_broad S trial ha hWide hAngular windows hRate hW
    hPay hCap hs hx.entry hFloor hLive hValid hArc
  obtain ⟨_,motion,_⟩ := high_solved_motion S trial D F p o bnd hU hr ha hWide hAngular
    windows hRate hW hPay hCap hSlow hs hx.entry hRange hLive hValid hArc
  exact high_wait_of_motion S trial D F p o ha hWide hAngular hW hs hδ hx hFloor hLive hValid hArc
    arc tangent motion

end QG.Scalar.Fields
