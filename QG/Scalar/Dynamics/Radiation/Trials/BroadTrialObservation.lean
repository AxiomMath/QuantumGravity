import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialRay
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadTrialSegment
import QG.Scalar.Fields.Newton.Evolution.HighSelectedTime

/-! The installed time insertion at the endpoint of the fitted closing ray. -/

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

open Witness QG.Approximation Canonical Einstein
open QG.Scalar.Integration.RegisteredContinuation (WindowTests)

variable {U : UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (bnd : PhysicalRadialBounds S.low U) (hU : U.fit = S.fit)
    (hr : F.radial = RadialRegistration.factor S.core bnd)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hW : TrialOnsets S.design.windows)
    (hG : BroadTrialEstimate S trial)
    {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}

local notation "ops" => RadialRegistration.operating S.core o
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)

include hU hr windows hRate hW hG

/-- The same full scalar works along the ray and in the raw clock graph.
Only the incident centre needs angular separation. -/
theorem broad_trial_observation {Y : Realized c} {e : Canonical.Background Y}
    {s : History} {r : Amp} (hs : SmallSignal L b) (hx : BroadEntry c L b x)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hGap : ∀ᶠ n in atTop, let y := toEnergy c (x n)
      ‖L n • flux y‖ + 2*(L n)^(9/10:ℝ) ≤ L n*xNorm 0 y^2 +
        L n * (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c y) (L n) i))
    (hw : Canonical.ReturnWave e s r)
    (hFit : FittedReturn e s b (fun n => toEnergy c (x n))) :
    let z := fun n => toEnergy c (x n)
    ∃ g : ℕ → ℝ → Amp,
      (∀ᶠ n in atTop, broadTrialEnergy S trial (L n) 0 = 0 ∧ ∀ t ∈ Icc (0:ℝ) 1,
        HasDerivAt (fun u : ℝ => broadTrialEnergy S trial (L n) (u • z n))
          (2*(pairAmp (g n t) (z n)).re) t) ∧
      (∀ j : ℕ, ∃ K ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 1,
        ScalarModel.X j (g n t - t • z n) ∧ xNorm j (g n t - t • z n) ≤ K * |b n|^4) ∧
      BroadTimeSteps (D.factors F p ops) completedSectors L b z (fun n => g n 1)
        (fun n => broadTrialEnergy S trial (L n) (z n)) := by
  intro z
  have hb := tendsto_nhds_of_tendsto_nhdsWithin hs.2
  obtain ⟨g₁,hg₁,_,hTime,_⟩ := high_selected_time S trial D F p o bnd hU hr
    windows hRate hW hs.1 hb hx hFloor hLive (b' := b) (hs.2.eventually self_mem_nhdsWithin) hGap
  have hBand : ∀ᶠ n in atTop, let d := L n*xNorm 0 (z n)^2
      0 < d ∧ d ∈ Icc (31/32*d) (33/32*d) := by
    filter_upwards [hs.1.eventually_gt_atTop 0,hFloor] with n hl hn
    intro d
    have hd : 0 < d := (Real.rpow_pos_of_pos hl _).trans_le hn.2
    exact ⟨hd,by linarith,by linarith⟩
  have hEnd : ∀ᶠ n in atTop, BroadTrialGradient c (broadTrialEnergy S trial (L n))
      (z n) (z n + g₁ n) := by
    filter_upwards [hs.1.eventually_ge_atTop 0,hBand,hLive,hg₁] with n hl hd hList hg
    exact broad_trial_gradient_live S trial hl (hFit.1 n) hg.1 hd.1 hList hd.2 hg.2.2
  obtain ⟨g,he,hg⟩ := broad_trial_ray S trial windows hRate hW hs hx hEnd
  obtain ⟨hRay,hPrice⟩ := broad_trial_segment S trial hs hx hw hFit hG hg
  refine ⟨g,hRay,hPrice,?_⟩
  intro φ hφ R C v hv j
  filter_upwards [hTime φ hφ R C v hv j,hφ.eventually hBand,hφ.eventually hLive,
    hφ.eventually (hs.1.eventually_ge_atTop 0)] with n ht hd hList hl
  rw [he,broad_trial_energy_live S trial hl hd.1 hList hd.2,← xNorm_zero_eq_normAmp]
  exact ht

end QG.Scalar.Dynamics.Radiation
