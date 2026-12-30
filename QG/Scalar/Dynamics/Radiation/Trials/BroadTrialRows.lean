import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialPrice
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadTrialGradientUnique
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialInvalid
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadTrialLowLine
import QG.Scalar.Geometry.Flow.EinsteinFlow

/-! The full gradient bound from the individual retained rows of the
physical phase. The other cases include all smooth energy centres. -/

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

open QG.Scalar.Geometry (lower_X xNorm_nonneg xNorm_eq_of_ae xNorm_zero)

/-- A single retained dyad suffices for the uniform gradient estimate. -/
def BroadTrialRows : Prop :=
  ∀ m : ℕ, ∃ k ≥ 2, ∃ K ≥ (0:ℝ), ∃ ε > (0:ℝ), ∀ᶠ l : ℝ in atTop,
    ∀ {y : Amp} (hy : SmoothEnergy y), xNorm k y ≤ ε → xNorm 0 y^2 ≤ c.mass*S.blocks.a/4 →
    (broadShareStage S.design.windows l)^(-6:ℝ) < xNorm 0 y^2 →
    l^(99/100:ℝ) ≤ l*xNorm 0 y^2 → ∀ {B : Finset ℕ},
    HighLive (c.mass*S.blocks.a) (l*xNorm 0 y^2) B → ∀ i ∈ B,
      BroadTrialSymbol c (hy 2) m (fun f => newtonSignedValue S.design trial.stages f l i)
        (K * xNorm k y^2)

/-- Use the exact live dyads, including the empty sum, at every
centre outside the free regimes. -/
theorem broad_trial_estimate_of_rows (hW : TrialOnsets S.design.windows)
    (rows : BroadTrialRows S trial) : BroadTrialEstimate S trial := by
  intro m
  obtain ⟨k,hk,K,hK,ε,hε,price⟩ := rows m
  have ha := trial.bounds.scale_pos
  have hr : 0 < c.mass*S.blocks.a/4 := div_pos ha (by norm_num)
  refine ⟨k,2*K,by positivity,min ε (min 1 (Real.sqrt (c.mass*S.blocks.a/4))),
    lt_min hε (lt_min zero_lt_one (Real.sqrt_pos.mpr hr)),?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),broad_trial_low_uniform S trial hW,price]
    with l hl low row y g hy hg hSmall
  obtain ⟨hs,hSmall⟩ := le_min_iff.mp hSmall
  have hFree (h : BroadTrialGradient c (broadTrialEnergy S trial l) y y) :
      xNorm m (g-y) ≤ 2*K*xNorm k y^2 := by
    rw [xNorm_eq_of_ae m ((hg.unique h).sub (Filter.EventuallyEq.rfl (f := y))),
      sub_self,xNorm_zero]
    positivity
  by_cases valid : Amplitude (toAmp c y)
  case neg =>
    exact hFree (broad_trial_gradient_free hy fun v hv _ =>
      Eventually.of_forall (broad_trial_invalid S trial hl valid v hv))
  by_cases hLow : xNorm 0 y^2 ≤ (broadShareStage S.design.windows l)^(-6:ℝ) ∨
      l*xNorm 0 y^2 < l^(99/100:ℝ)
  · have hUnit := (lower_X hk (hy k)).2.trans (hSmall.trans (min_le_left _ _))
    exact hFree (broad_trial_gradient_free hy fun v hv hw =>
      low y hy hUnit hLow _ (fun j => (newton_energy_label c j hv (hw (j+1))).1))
  push Not at hLow
  obtain ⟨hFloor,hHigh⟩ := hLow
  have hd : 0 < l*xNorm 0 y^2 := (Real.rpow_pos_of_pos hl _).trans_le hHigh
  have hSize : xNorm 0 y^2 ≤ c.mass*S.blocks.a/4 := by
    have h := (lower_X (Nat.zero_le k) (hy k)).2.trans (hSmall.trans (min_le_right _ _))
    exact (pow_le_pow_left₀ (xNorm_nonneg _ _) h 2).trans_eq (Real.sq_sqrt hr.le)
  obtain ⟨B,hB⟩ := high_live_exists S trial hd
  obtain ⟨v,hv,hBound⟩ := broad_trial_gradient_finite S trial hl hy valid hd hB
    (broad_trial_symbol_sum B (F := fun i f => newtonSignedValue S.design trial.stages f l i)
      (row hy hs hSize hFloor hHigh hB))
  rw [xNorm_eq_of_ae m ((hg.unique hv).sub (Filter.EventuallyEq.rfl (f := y))),
    add_sub_cancel_left,mul_assoc]
  exact hBound.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hB.card ha)
    (mul_nonneg hK (sq_nonneg _)))

end QG.Scalar.Dynamics.Radiation
