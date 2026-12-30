import QG.Scalar.Dynamics.Radiation.ThinShells.BroadThinPath
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadThinLabel
import QG.Scalar.Dynamics.Radiation.ThinShells.LargeBroadThinInput
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadThinGrowth
import QG.Scalar.Fields.Newton.Evolution.HighLiveCurve

/-! The moving entrance on the selected extension of the physical solution. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open Geometry.Dirichlet
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open Einstein
open scoped Topology
open private high_live_energy_tendsto from QG.Scalar.Fields.Newton.Evolution.HighLiveCurve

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

/-- Take a date on an extension whose range is covered by the solved
segment. The threshold for the two growth estimates may depend on the
order. Only one weighted increment from free flight is needed. -/
theorem broad_thin_entry {b : ℕ → ℝ} {z : ℕ → ℝ → Amp}
    (hb : Tendsto b atTop (𝓝 0)) (hx : BroadEntry c L b x)
    (hLabel : ∀ n s, Amplitude (toAmp c (z n s)) ∧
      ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c (z n s))))
    (hDates : ∀ᶠ n in atTop, ∀ s, ∃ q, |q| ≤ T ∧ z n s = y n q)
    (hGrowth : ∀ m, 6 ≤ m → ∃ C ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T →
      xNorm m (y n s) ≤ C * xNorm m (toEnergy c (x n)))
    (hIR : ∃ K ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ q, |q| ≤ T →
      let d := toAmp c (y n q - freeFlight q (toEnergy c (x n)))
      Amplitude (weightAmp (labelWeight 1) d) ∧
      normAmp (weightAmp (labelWeight 1) d) ≤ K * |b n|) :
    ∀ s : ℕ → ℝ, BroadEntry c L b (fun n => toAmp c (z n (s n))) := by
  have hy : ∀ᶠ n in atTop, ∀ s, |s| ≤ T → SmoothEnergy (y n s) := by
    filter_upwards [hPath] with n path s hs
    obtain ⟨_,_,sol,_⟩ := path
    exact (sol.2 s (abs_le.mp hs)).2.1
  obtain ⟨growth,small⟩ := broad_thin_growth hx.input hb hy hGrowth
  obtain ⟨K,hK,weight⟩ := hIR
  have hr : 0 < min 1 (Real.sqrt (c.mass*S.blocks.a)/4) :=
    lt_min zero_lt_one (div_pos (Real.sqrt_pos.mpr trial.bounds.scale_pos) (by norm_num))
  have he := ((high_live_energy_tendsto c hx.input hb 0).pow 2).eventually_le_const
    (show (0:ℝ)^2 < c.mass*S.blocks.a/4 by
      rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact div_pos trial.bounds.scale_pos (by norm_num))
  intro s
  have hAt : ∀ᶠ n in atTop, ∃ q, |q| ≤ T ∧ z n (s n) = y n q :=
    hDates.mono fun n hn => hn (s n)
  constructor
  · apply broad_thin_input hx.input (fun n => (hLabel n _).1) (fun n => (hLabel n _).2)
    · filter_upwards [hy,hAt] with n hy₀ hn
      obtain ⟨q,hq,heq⟩ := hn
      rw [heq]
      exact hy₀ q hq
    · intro j
      obtain ⟨C,hC,step⟩ := growth j
      refine ⟨C,hC,?_⟩
      filter_upwards [step,hAt] with n hstep hn
      obtain ⟨q,hq,heq⟩ := hn
      rw [heq]
      exact hstep q hq
    · refine ⟨K,hK,?_⟩
      filter_upwards [weight,hAt] with n hw hn
      obtain ⟨q,hq,heq⟩ := hn
      rw [heq]
      exact ⟨q,hw q hq⟩
  · apply broad_thin_path S trial windows hPay hcap hL hFloor hLive hPath hx.intervals he
    · filter_upwards [hy,weight,small _ hr] with n hy₀ hw hsmall q hq
      exact ⟨(broad_thin_label (hx.input.weighted n 1) (hy₀ q hq) (hw q hq).1).1,hsmall q hq⟩
    · filter_upwards [hAt] with n hn
      obtain ⟨q,hq,heq⟩ := hn
      rw [heq]
      exact ⟨q,hq,toEnergy_toAmp c _⟩

end QG.Scalar.Dynamics.Radiation
