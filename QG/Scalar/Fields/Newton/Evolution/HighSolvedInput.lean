import QG.Scalar.Fields.Newton.Evolution.HighSolvedEnergy
import QG.Scalar.Fields.Newton.Evolution.HighSolvedLow
import QG.Scalar.Fields.Newton.Evolution.HighIncrementInput
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadLabelPrice
import QG.Scalar.Dynamics.Radiation.Shares.BroadShareCost

/-! The signed quadratic gain on the full physical label scale.
The comparison date for an exterior argument is its clamped date. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (lower_X xNorm_nonneg)
open QG.Scalar.Dynamics.Einstein (MiddleInput)
open QG.Scalar.Dynamics.Radiation
open private softBall_weight_flight from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftBall
open private normAmp_flight from QG.Scalar.Fields.Returns.Closing.RareReturnFlightCost

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)
    {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {τ : ℝ} {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    (hs : SmallSignal L b) (hx : MiddleInput (fun n => |b n|) x) (hτ : 0 ≤ τ)
    (hClock : ∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ L n*xNorm 0 (toEnergy c (x n))^2)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hValid : ∀ n s, Amplitude (toAmp c (z n s)) ∧
        ∀ m, Amplitude (weightAmp (labelWeight m) (toAmp c (z n s))))
    (hArc : ∀ᶠ n in atTop, ∃ hl : 0 < L n,
      HighSolvedArc S trial hl (B n) (x n) τ (y n) (z n) (grad n))

include ha hWide hAngular hs hx hτ hClock hLive hValid hArc

/-- Energy increments at every fixed order and the singular first
label price suffice for all label weights, including on moving dates. -/
theorem high_solved_increment {s q : ℕ → ℝ}
    (hDate : ∀ᶠ n in atTop, |q n| ≤ τ+1 ∧ z n (s n) = y n (q n)) :
    MiddleInput (fun n => (b n)^2)
      (fun n => toAmp c (z n (s n)) - freeFlight (q n) (x n)) := by
  have hb : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using (tendsto_nhds_of_tendsto_nhdsWithin hs.2).abs
  have hne : ∀ᶠ n in atTop, b n ≠ 0 := hs.2.eventually self_mem_nhdsWithin
  have hb₀ := hne.mono fun _ h => abs_pos.mpr h
  have hInc : MiddleInput (fun n => |b n|^2)
      (fun n => toAmp c (z n (s n)) - freeFlight (q n) (x n)) := by
    apply high_increment_input c hx (y := fun n => z n (s n)) (t := q)
      (fun n => (hValid n _).1) (fun n => (hValid n _).2)
    · obtain ⟨C,hC,hFirst⟩ := high_solved_weight S trial ha hWide hAngular
        hs.1 hb hb₀ hx hτ hClock hLive hArc
      refine ⟨C*(τ+1),by positivity,?_⟩
      filter_upwards [hDate,hFirst] with n hn h
      rw [hn.2]
      exact (h (q n) hn.1).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hn.1 hC) (sq_nonneg _))
    · intro m
      obtain ⟨C,hC,hEnergy⟩ := high_solved_energy S trial ha hWide hAngular
        hs.1 hb hb₀ hx hτ hClock hLive hArc m
      refine ⟨C,hC,?_⟩
      filter_upwards [hDate,hEnergy] with n hn h
      rw [hn.2]
      exact h _ hn.1
  simpa only [sq_abs] using hInc

/-- The clamped physical labels meet the incident bound even when
the observation dates vary with the laboratory length. -/
theorem high_solved_input (s : ℕ → ℝ) :
    MiddleInput (fun n => |b n|) (fun n => toAmp c (z n (s n))) := by
  have hDate : ∀ᶠ n in atTop, ∃ q, |q| ≤ τ+1 ∧ z n (s n) = y n q := by
    filter_upwards [hArc] with n hn
    obtain ⟨_,h⟩ := hn
    exact h.dates (s n)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hDate
  choose! q hq using hN
  have hInc := high_solved_increment S trial ha hWide hAngular hs hx hτ hClock hLive
    hValid hArc (s := s) (q := q) (eventually_atTop.mpr ⟨N,hq⟩)
  have hSmall : ∀ᶠ n in atTop, (b n)^2 ≤ |b n| := by
    have hb := tendsto_nhds_of_tendsto_nhdsWithin hs.2
    filter_upwards [hb.abs.eventually_le_const (by simp : |(0:ℝ)| < 1)] with n hn
    rw [← sq_abs, pow_two]
    exact mul_le_of_le_one_right (abs_nonneg _) hn
  have hFree : MiddleInput (fun n => |b n|) (fun n => freeFlight (q n) (x n)) := by
    refine ⟨fun n => freeFlight_valid _ (hx.valid n),?_,?_⟩
    · intro n m
      rw [softBall_weight_flight]
      exact freeFlight_valid _ (hx.weighted n m)
    · intro m
      obtain ⟨C,hC,h⟩ := hx.size m
      refine ⟨C,hC,h.mono ?_⟩
      intro n hn
      rwa [softBall_weight_flight,normAmp_flight]
  simpa only [sub_add_cancel] using broad_input_add (broad_input_mono hInc hSmall) hFree

/-- The weighted increment required by ResponseHighWait on the
same date as the radial transfer. -/
theorem high_solved_share_cost (δ t : ℝ) (ht : |t| ≤ τ) :
    MiddleInput (fun n => broadShareCost S.design.windows δ S.blocks.a L b n * (b n)^2)
      (fun n => toAmp c (z n t) - freeFlight t (x n)) := by
  refine broad_input_mono (high_solved_increment S trial ha hWide hAngular hs hx hτ hClock hLive
    hValid hArc (s := fun _ => t) (q := fun _ => t) ?_) ?_
  · filter_upwards [hArc] with n hn
    obtain ⟨_,h⟩ := hn
    exact ⟨ht.trans (lt_add_one _).le,h.agree t ht⟩
  · exact .of_forall fun n => le_mul_of_one_le_left (sq_nonneg _) (broad_share_cost _ _ _ _ _ n)

end QG.Scalar.Fields
