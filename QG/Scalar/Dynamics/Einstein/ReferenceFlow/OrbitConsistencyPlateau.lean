import QG.Scalar.Integration.Propagation.RegisteredChosenTrial
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyCap
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseBall
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseTranslation
import QG.Scalar.Laboratory.Newton.Flow.NewtonRowTranslation
import QG.Scalar.Laboratory.Newton.Flow.NewtonUniformVariation

/-! Uniform plateau row estimates for a chosen physical trial. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Recognition Fields Scattering QG.Scalar.Laboratory
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- The unbounded real reserve schedule of a chosen trial is also
unbounded as a schedule of natural numbers. -/
theorem orbit_trial_top {c : Constants} {A : CollisionData} {S : RadialRegistration.Selection c A}
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀) :
    Tendsto b atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [trial.unbounded.eventually_ge_atTop (k : ℝ)] with j hj
  exact_mod_cast hj

/-- Before choosing an approximation tolerance, one jet bound works
on the whole phase ball for the chosen trial and dilation interval. -/
theorem orbit_consistency_plateau (c : Constants) :
    ∃ a₀ > (0 : ℝ), ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
      {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀),
      S.blocks.a ≤ a₀ → ∀ R : ℝ, ∃ D > (0 : ℝ),
        ∀ {H : ℝ} {Q : Set ↥freeSpace}, IsCompact Q →
          NewtonScaledReference c S.blocks.a (4*Real.sqrt (c.mass*S.blocks.a)) H Q →
          ∀ {ε : ℝ}, 0 < ε → ∀ᶠ i : ℕ in atTop, ∀ {L : ℝ} (hL : 0 < L),
            L/scale i ∈ Icc 1 R →
            let f := newtonPhysicalRow S.design trial.stages hL i
            NewtonKernelPair f ∧ (∀ v z, f (newtonTranslate v z) = f z) ∧
              (∀ z : ↥freeSpace, ‖z‖ ≤ newtonPhaseRadius c S.blocks.a →
                NewtonKernelJets 6 z f D D D) ∧
              ∀ z ∈ Q, weakNorm (newtonGradient f z -
                newtonDyadGradient c S.blocks.a (L/scale i) (strongFree z)
                  (H-strongFree z) z ((trialEinsteinPhysicalGradient c).gradient z)) ≤ ε := by
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  obtain ⟨r, K, M, hr, hK, hM, rows⟩ := newton_row_jets c (T := 4 * Real.sqrt c.mass)
    (by positivity)
  obtain ⟨r', K', hr', _, variation⟩ := newton_uniform_variation c
  obtain ⟨a₀, ha₀, cap⟩ := newton_energy_cap c (lt_min hr hr')
    (hK.trans_le (le_max_left K K')) hM
  refine ⟨a₀, ha₀, ?_⟩
  intro A S b ℓ C₀ trial hSmall R
  let a := S.blocks.a
  let t := 4*Real.sqrt (c.mass*a)
  have ha : 0 < a := S.fit.region.a_pos
  have ht : 0 < t := by dsimp only [t]; positivity
  have hT : 4 * Real.sqrt c.mass * Real.sqrt a = t := by
    rw [mul_assoc, ← Real.sqrt_mul hm.le]
  obtain ⟨_, _, _, hRadius, hBudget, hSaturation, _⟩ :=
    cap ⟨ha, hSmall⟩ trial.stages trial.controls
  have hBudgetRows : K*t^7 ≤ trial.stages.b₀*a^3 :=
    (mul_le_mul_of_nonneg_right (le_max_left K K') (pow_nonneg ht.le 7)).trans hBudget
  have hBudgetVariation : K'*t^7 ≤ trial.stages.b₀*a^3 :=
    (mul_le_mul_of_nonneg_right (le_max_right K K') (pow_nonneg ht.le 7)).trans hBudget
  have hb := orbit_trial_top trial
  obtain ⟨D, hD, lateRows⟩ := rows S.design trial.stages
    (hT.trans_le (hRadius.trans (min_le_left _ _))) (by
      change K * (4 * Real.sqrt c.mass * Real.sqrt a)^7 ≤ trial.stages.b₀*a^3
      rw [hT]
      exact hBudgetRows)
    hSaturation hb trial.width R 6
  refine ⟨D, hD, ?_⟩
  intro H Q hQ ref ε hε
  have lateVariation := variation S.design trial.stages ht (hRadius.trans (min_le_right _ _))
    hBudgetVariation hb trial.width hQ ref R hε
  filter_upwards [lateRows, lateVariation] with i hRows hVariation
  intro L hL hRatio f
  have hRow := hRows hL hRatio
  have htThree : 3*Real.sqrt (c.mass*a) ≤ 4 * Real.sqrt c.mass * Real.sqrt a := by
    rw [hT]
    exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)
  have onBall := newton_row_on_ball S.design trial.stages hL hRatio.1 hD.le
    (mul_nonneg hM.le (Real.sqrt_nonneg a)) htThree hRow.2
  refine ⟨hRow.1, ?_, fun z hz => (onBall z hz).2, hVariation hL hRatio⟩
  intro v z
  obtain ⟨y, hy, he⟩ := freeSpace_realize z.property
  rw [← (Subtype.ext he : trialStrongPoint hy = z), newtonTranslate_apply]
  exact newton_physical_row_translate S.design trial.stages hL i hy v

end QG.Scalar.Dynamics.Einstein
