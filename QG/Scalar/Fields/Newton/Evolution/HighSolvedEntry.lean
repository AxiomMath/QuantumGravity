import QG.Scalar.Fields.Newton.Evolution.HighSolvedInput
import QG.Scalar.Dynamics.Radiation.ThinShells.BroadThinEntry

/-! Weighted entrance and thin intervals at arbitrary moving dates of
the actual signed solution. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (lower_X xNorm_nonneg)
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Dynamics.Radiation
open QG.Scalar.Dynamics.Einstein (MiddleInput)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hPay : ∀ᶠ j in atTop, broadThinCost bits ℓ j ≤ |rate j|)
    (hCap : S.blocks.a ≤ broadThinCap c)
    {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {τ : ℝ} {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    (hs : SmallSignal L b) (hx : BroadEntry c L b x) (hτ : 0 ≤ τ)
    (hClock : ∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ L n*xNorm 0 (toEnergy c (x n))^2)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hValid : ∀ n s, Amplitude (toAmp c (z n s)) ∧
        ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c (z n s))))
    (hArc : ∀ᶠ n in atTop, ∃ hl : 0 < L n,
      HighSolvedArc S trial hl (B n) (x n) τ (y n) (z n) (grad n))

include windows hPay hCap ha hWide hAngular hs hx hτ hClock hLive hValid hArc

/-- The same solution supplies every moving BroadEntry, including
dates in the clamped part of the path. -/
theorem high_solved_entry (s : ℕ → ℝ) :
    BroadEntry c L b (fun n => toAmp c (z n (s n))) := by
  have hb : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using (tendsto_nhds_of_tendsto_nhdsWithin hs.2).abs
  have hne : ∀ᶠ n in atTop, b n ≠ 0 := hs.2.eventually self_mem_nhdsWithin
  have hb₀ := hne.mono fun _ h => abs_pos.mpr h
  obtain ⟨C,hC,hSize⟩ := high_solved_size S trial ha hWide hAngular hs.1 hb hb₀
    hx.input hτ hClock hLive hArc (m := 6) le_rfl
  obtain ⟨_,_,hIR⟩ := high_solved_weight S trial ha hWide hAngular hs.1 hb hb₀
    hx.input hτ hClock hLive hArc
  have hr : 0 < min 1 (Real.sqrt (c.mass*S.blocks.a)/4) :=
    lt_min zero_lt_one (div_pos (Real.sqrt_pos.mpr trial.bounds.scale_pos) (by norm_num))
  have hSmall := (hb.const_mul C).eventually_le_const
    (by simpa only [mul_zero] using hr : C*0 < min 1 (Real.sqrt (c.mass*S.blocks.a)/4))
  refine ⟨high_solved_input S trial ha hWide hAngular hs hx.input hτ hClock hLive hValid hArc s,?_⟩
  refine broad_thin_path S trial windows hPay hCap (T := τ+1) (grad := grad) (y := y)
    hs.1 hClock hLive ?_ hx.intervals ?_ ?_ ?_
  · filter_upwards [hArc] with n hn
    obtain ⟨hl,h⟩ := hn
    exact ⟨2,highBank S trial hl (B n),h.solution,h.price.1,h.value,
      fun q _ => ⟨(h.gradient q).1 2,(h.gradient q).2⟩⟩
  · filter_upwards [hArc] with n hn
    obtain ⟨_,h⟩ := hn
    exact h.incident.2
  · filter_upwards [hArc,hSize,hIR,hSmall] with n hn hy hw hq q hqt
    obtain ⟨_,h⟩ := hn
    exact ⟨(broad_thin_label (hx.input.weighted n 1) (h.smooth q) (hw q hqt).1).1,
      (lower_X (by decide : 2 ≤ 6) (h.smooth q 6)).2.trans ((hy q hqt).1.trans hq)⟩
  · filter_upwards [hArc] with n hn
    obtain ⟨_,h⟩ := hn
    obtain ⟨q,hq,he⟩ := h.dates (s n)
    rw [he]
    exact ⟨q,hq,toEnergy_toAmp c _⟩

end QG.Scalar.Fields
