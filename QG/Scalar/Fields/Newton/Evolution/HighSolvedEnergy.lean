import QG.Scalar.Fields.Newton.Evolution.HighSolvedSize
import QG.Scalar.Fields.Newton.Evolution.HighForcedFlight

/-! Quadratic difference from free flight in every energy norm. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Dynamics.Einstein (MiddleInput)
open QG.Scalar.Geometry (lower_X)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)

include ha hWide hAngular

/-- At each fixed order, the difference from free flight is quadratic in
the incident strength, uniformly on the full signed solved interval. -/
theorem high_solved_energy {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    {τ : ℝ} {y z : ℕ → ℝ → Amp} {grad : ℕ → Amp → Amp}
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hb₀ : ∀ᶠ n in atTop, 0 < b n) (hx : MiddleInput b x) (hτ : 0 ≤ τ)
    (hClock : ∀ᶠ n in atTop, L n^(99/100:ℝ) ≤ L n*xNorm 0 (toEnergy c (x n))^2)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hArc : ∀ᶠ n in atTop, ∃ hl : 0 < L n,
      HighSolvedArc S trial hl (B n) (x n) τ (y n) (z n) (grad n))
    (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ τ + 1 →
      xNorm m (y n s - freeFlight s (toEnergy c (x n))) ≤ C * (b n)^2 := by
  let k := max 6 (m + 1)
  obtain ⟨D, hD, hSize⟩ :=
    high_solved_size S trial ha hWide hAngular hL hb hb₀ hx hτ hClock hLive hArc
      (m := k) (le_max_left _ _)
  have hT : 0 ≤ τ + 1 := by positivity
  refine ⟨2 * (τ + 1) * D, by positivity, ?_⟩
  filter_upwards [hArc, hSize] with n hArcₙ hSizeₙ
  obtain ⟨hl, h⟩ := hArcₙ
  intro s hs
  have hZero : |(0 : ℝ)| ≤ τ + 1 := abs_zero.trans_le hT
  have hSegment : uIcc 0 s ⊆ Icc (-(τ + 1)) (τ + 1) :=
    uIcc_subset_Icc (abs_le.mp hZero) (abs_le.mp hs)
  have hForce (q : ℝ) (hq : q ∈ uIcc 0 s) :
      SmoothEnergy (grad n (y n q)) ∧ xNorm (m + 1) (grad n (y n q) - y n q) ≤ D * (b n)^2 := by
    have hg := (h.gradient q).1
    have hDiff := x_sub (hg k) (h.smooth q k)
    exact ⟨hg, (lower_X (le_max_right _ _) hDiff).2.trans
      (hSizeₙ q (abs_le.mpr (hSegment hq))).2.1⟩
  calc
    _ ≤ 2 * |s| * (D * (b n)^2) := high_forced_flight h.solution h.incident.1 m hs hForce
    _ ≤ 2 * (τ + 1) * (D * (b n)^2) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by norm_num)) (mul_nonneg hD.le (sq_nonneg _))
    _ = _ := (mul_assoc (2 * (τ + 1)) D ((b n)^2)).symm

end QG.Scalar.Fields
