import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadLabelLocal
import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialRay
import QG.Scalar.Fields.Newton.Evolution.HighLiveCurve

/-! Bounded trial gradients on finite-label neighbourhoods of broad entries. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering QG.Spectral QG.Scalar.Laboratory
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Geometry (xNorm_add_le)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open private high_live_energy_tendsto from QG.Scalar.Fields.Newton.Evolution.HighLiveCurve

set_option autoImplicit false

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hW : TrialOnsets S.design.windows)
    (hG : BroadTrialEstimate S trial)

include windows hRate hW hG in
/-- On the tail of a broad entry, each point has a finite-label neighbourhood
on which the trial gradient exists and has order-zero norm at most one. -/
theorem broad_trial_local {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hs : SmallSignal L b) (hx : BroadEntry c L b x) :
    ∀ᶠ n in atTop, BroadTrialLocal c (broadTrialEnergy S trial (L n)) (x n) := by
  refine broad_label_ball_local hs hx (fun n z => ∃ g,
    BroadTrialGradient c (broadTrialEnergy S trial (L n)) (toEnergy c z) g ∧ xNorm 0 g ≤ 1) ?_
  intro z hz
  obtain ⟨k, K, _, ε, hε, hEstimate⟩ := hG 0
  let y (n : ℕ) := toEnergy c (z n)
  have hy (n : ℕ) : SmoothEnergy (y n) := fun m =>
    (newton_energy_label c m (hz.input.valid n) (hz.input.weighted n (m + 1))).1
  have hb := tendsto_nhds_of_tendsto_nhdsWithin hs.2
  have hk := high_live_energy_tendsto c hz.input hb k
  have h0 := high_live_energy_tendsto c hz.input hb 0
  have hLimit : Tendsto (fun n => K * xNorm k (y n)^2 + xNorm 0 (y n)) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
      using ((hk.pow 2).const_mul K).add h0
  filter_upwards [broad_trial_all S trial windows hRate hW hs hz, hs.1.eventually hEstimate,
    hk.eventually_le_const hε, hLimit.eventually_le_const zero_lt_one]
    with n hRay hLocal hSmall hBound
  obtain ⟨g, hg⟩ := hRay 1 ⟨zero_le_one, le_rfl⟩
  simp only [one_smul] at hg
  have hTriangle := xNorm_add_le (x_sub (hg.1 0) (hy n 0)) (hy n 0)
  rw [sub_add_cancel] at hTriangle
  refine ⟨g, hg, hTriangle.trans ?_⟩
  exact (add_le_add (hLocal (y n) g (hy n) hg hSmall) le_rfl).trans hBound

end QG.Scalar.Dynamics.Radiation
