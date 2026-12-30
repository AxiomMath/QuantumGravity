import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadArcBounds
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadQuarterPrice

/-! The quarter-weight price gives the zeroth label price on the signed arc. -/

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

open Einstein MeasureTheory

variable {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {y g : ℕ → ℝ → Amp} {t : ℝ}
    {U₁ Q : ℕ → ℝ → Module.End ℂ (movingEnergyCore (completedSectors.jointEnergy c.hbar 1))}
    (hs : SmallSignal L b) (hG : BroadTrialEstimate S trial)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (arc : BroadTrialArc S trial L b x B y g t)
    (h : HighExpansion c (uIcc 0 t) L y
        (fun n => (L n)⁻¹ • ∑ i ∈ B n, trial.stages.rows S.design i)
        (fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i) U₁ Q)

include hs hG hFloor hLive arc h

theorem broad_arc_quarter {δ : ℝ}
    (hQ : ∃ K ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) t,
      normAmp (weightAmp broadQuarterWeight ((-Complex.I) • toAmp c (g n s))) ≤
        K * (broadShareCost S.design.windows δ S.blocks.a L b n * (b n)^2)) :
    ∃ K ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0:ℝ) t,
      normAmp (weightAmp (labelWeight 0) (g n s)) ≤
        K * (broadShareCost S.design.windows δ S.blocks.a L b n * (b n)^2) := by
  obtain ⟨_, _, _, hAt, _, _⟩ := broad_arc_dynamics S trial hs hG hFloor hLive arc h
  obtain ⟨C, hC, hCn⟩ := broad_path_gradient S trial
    (g := fun n s => (-Complex.I) • toAmp c (g n s))
    t hs hG arc.entry (arc.continuous.mono fun _ hn => hn.2) hAt 1
  obtain ⟨K, hK, hKn⟩ := hQ
  refine ⟨Real.sqrt c.hbar * (2 * C + K), by positivity, ?_⟩
  filter_upwards [h.arc_line arc.equation, hCn, hKn] with n hJet hNorm hPrice s hS
  obtain ⟨_, hD⟩ := hJet s hS
  obtain ⟨hX, hBound⟩ := hNorm s hS
  let d := broadShareCost S.design.windows δ S.blocks.a L b n * (b n)^2
  have hScale : (b n)^2 ≤ d := by
    simpa only [d, one_mul] using mul_le_mul_of_nonneg_right
      (broad_share_cost S.design.windows δ S.blocks.a L b n) (sq_nonneg (b n))
  have hOrder : xNorm 1 ((-Complex.I) • toAmp c (g n s)) ≤ C * d :=
    hBound.trans (mul_le_mul_of_nonneg_left hScale hC)
  calc
    _ ≤ Real.sqrt c.hbar * (2 * xNorm 1 ((-Complex.I) • toAmp c (g n s)) +
        normAmp (weightAmp broadQuarterWeight ((-Complex.I) • toAmp c (g n s)))) :=
      (broad_quarter_price c hD.valid (hD.weighted 0) hX).2
    _ ≤ Real.sqrt c.hbar * (2 * (C * d) + K * d) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hOrder (by norm_num)) (hPrice s hS))
        (Real.sqrt_nonneg _)
    _ = _ := by
      change Real.sqrt c.hbar * (2 * (C * d) + K * d) = (Real.sqrt c.hbar * (2 * C + K)) * d
      ring

end QG.Scalar.Dynamics.Radiation
