import QG.Scalar.Dynamics.Radiation.ThinShells.BroadThinBank
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadThinIntervals

/-! Propagation of thin radial intervals on the signed physical equation. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open Geometry.Dirichlet
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open Einstein
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hPay : ∀ᶠ j in atTop, broadThinCost bits ℓ j ≤ |rate j|)
    (hcap : S.blocks.a ≤ broadThinCap c)

include windows hPay hcap

variable {L : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ} {T : ℝ}
    {y : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    (hL : Tendsto L atTop atTop)
    (hFloor : ∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ L n*xNorm 0 (toEnergy c (x n))^2)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hPath : ∀ᶠ n in atTop, ∃ (r : ℝ) (V : ↥freeSpace → ℝ),
      solves r (grad n) (toEnergy c (x n)) (y n) T ∧ NewtonKernelPair V ∧
      (∀ {f : Amp}, Amplitude f → ∀ h : X 2 (toEnergy c f),
        V (trialStrongPoint h) = ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) ∧
      ∀ q, |q| ≤ T → X 2 (grad n (y n q)) ∧
        newtonPoint (grad n (y n q)) =
          newtonPoint (y n q) + newtonGradient V (newtonPoint (y n q)))

include hL hFloor hLive hPath

/-- One fixed bank serves the entire interval. The time may depend
on the clock and the entrance and endpoint may be given a.e. -/
theorem broad_thin_path {z : ℕ → Amp} (hx : OpeningIntervals c L x)
    (he : ∀ᶠ n in atTop, xNorm 0 (toEnergy c (x n))^2 ≤ c.mass*S.blocks.a/4)
    (hY : ∀ᶠ n in atTop, ∀ q, |q| ≤ T → Amplitude (toAmp c (y n q)) ∧
      xNorm 2 (y n q) ≤ min 1 (Real.sqrt (c.mass*S.blocks.a)/4))
    (hz : ∀ᶠ n in atTop, ∃ t, |t| ≤ T ∧ toEnergy c (z n) =ᵐ[volume] y n t) :
    OpeningIntervals c L z := by
  apply broad_thin_intervals hL hx
  have hT := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).comp hL).eventually_ge_atTop T
  filter_upwards [hL.eventually (broad_thin_bank S trial windows hPay hcap),
    hFloor,hLive,hPath,he,hY,hz,hT] with n bank floor live path bound small endpt htn
  obtain ⟨r,V,sol,hV,hVal,hG⟩ := path
  obtain ⟨t,ht,hz⟩ := endpt
  refine ⟨r,T,t,grad n,y n,sol,ht,ht.trans htn,hz,?_⟩
  let H := fun p => strongFree p + V p
  have hD (p : ↥freeSpace) : HasFDerivAt H (trialWeakPhasePair (p + newtonGradient V p)) p := by
    rw [map_add]
    exact (strongFree_hasFDerivAt p).fun_add (hV p)
  have hH : NewtonKernelPair H := .of_exists fun p => ⟨_,hD p⟩
  have hF {f : Amp} (hf : Amplitude f) (h : X 2 (toEnergy c f)) :
      H (trialStrongPoint h) = normAmp (toEnergy c f)^2 +
        ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i := by
    unfold H
    rw [strongFree_weakNorm,weakNorm_physical,hVal hf h]
  intro q hq
  have hSeg := uIcc_subset_Icc (abs_le.mp (abs_zero.le.trans ((abs_nonneg t).trans ht)))
    (abs_le.mp ht)
  have hq' := abs_le.mpr (hSeg hq)
  obtain ⟨hu,hg⟩ := hG q hq'
  exact bank bound floor live hH hF (sol.2 q (hSeg hq)).2.1
    (small q hq').1 (small q hq').2 hu (hg.trans (newton_gradient_eq (hD _)).symm)

end QG.Scalar.Dynamics.Radiation
