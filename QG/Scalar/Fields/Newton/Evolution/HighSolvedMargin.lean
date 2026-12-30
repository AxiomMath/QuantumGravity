import QG.Scalar.Fields.Newton.Angular.HighConeMargin
import QG.Scalar.Fields.Newton.Cubic.HighOrbitGap
import QG.Scalar.Fields.Newton.Evolution.HighSolvedArc

/-! The entrance cone margin persists at every date of the clamped solution. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Laboratory (newtonSignedValue)
open QG.Scalar.Dynamics.Einstein (OrbitActiveRange)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- The cone bound at the restart controls the signed energy and flux
margin at all dates on the same bank. -/
theorem high_solved_margin (ha : S.blocks.a ≤ highFlightCap c)
    (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hW : TrialOnsets S.design.windows) (hSlow : ∀ᶠ j in atTop, bits j ≤ j)
    {L : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ} {τ : ℝ} {y z : ℕ → ℝ → Amp}
    {grad : ℕ → Amp → Amp} (hL : Tendsto L atTop atTop)
    (hHigh : OrbitActiveRange c S.design.windows L x)
    (hEnergy : ∀ᶠ n in atTop, xNorm 0 (toEnergy c (x n))^2 ≤ 2)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hArc : ∀ᶠ n in atTop, ∃ hl : 0 < L n,
      HighSolvedArc S trial hl (B n) (x n) τ (y n) (z n) (grad n)) :
    ∀ᶠ n in atTop, ∀ s, ‖L n • flux (z n s)‖ + 2*(L n)^(9/10:ℝ) ≤
      L n*xNorm 0 (z n s)^2 + L n * (∑ i ∈ B n,
        newtonSignedValue S.design trial.stages (toAmp c (z n s)) (L n) i) := by
  have hCone := high_cone_margin c S trial hW (ha.trans (high_flight_cap c).2)
    hSlow hWide zero_lt_one
  filter_upwards [high_orbit_entrance hW hL hHigh,hEnergy,hLive,hArc,
    hL.eventually_ge_atTop 1,hL.eventually hCone] with n hEntry hEn hBank hSolved hOne hPay
  obtain ⟨hl,H⟩ := hSolved
  dsimp only at hEntry
  rw [← H.start] at hEntry hEn hBank
  have hd := (Real.rpow_pos_of_pos hl _).trans_le hEntry.2.1
  have hStart : ‖L n • flux (z n 0)‖ + 2*(L n)^(9/10:ℝ) ≤
      L n*xNorm 0 (z n 0)^2 + L n * (∑ i ∈ B n,
        newtonSignedValue S.design trial.stages (toAmp c (z n 0)) (L n) i) := by
    apply hPay (y := z n 0) (H.labels 0).1 (H.labels 0).2 (H.weighted 0) (H.small 0).le hEn
      (by simpa only [one_mul] using hEntry.1.le)
      ((div_le_self (Real.rpow_nonneg hl.le _) (by norm_num : (1 : ℝ) ≤ 4)).trans hEntry.2.1)
      ((Real.rpow_le_rpow_of_exponent_le hOne (by norm_num : (94/100 : ℝ) ≤ 95/100)).trans
        hEntry.2.2.le) hd _ hBank
    constructor <;> linarith only [hd]
  intro s
  rw [H.start] at hStart
  obtain ⟨hFlux,hEnergyAt⟩ := H.conserved s
  rw [hFlux, ← mul_add, hEnergyAt, mul_add]
  exact hStart

end QG.Scalar.Fields
