import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialGradient
import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadTrialExtract
import QG.Scalar.Fields.Newton.Evolution.HighLiveJet
import QG.Scalar.Fields.Newton.Readings.HighGradient

/-! Gradients at all energies of the closing ray, including its lowest clock regimes. -/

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

open QG.Scalar.Integration.RegisteredContinuation (WindowTests)
open QG.Scalar.Geometry (xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)

variable {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hW : TrialOnsets S.design.windows)
    {L b : ℕ → ℝ} {x : ℕ → Amp}

include trial in
/-- The incident floors give a live list on the whole tail. -/
theorem broad_trial_bank (hL : Tendsto L atTop atTop)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e) :
    ∃ B : ℕ → Finset ℕ, ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n) := by
  obtain ⟨B,hB⟩ := high_live_bank S trial L x
  refine ⟨B,?_⟩
  filter_upwards [hFloor,hL.eventually_gt_atTop 0] with n hn hl
  exact hB n ((Real.rpow_pos_of_pos hl _).trans_le hn.2)

include windows hRate hW

private theorem broad_trial_high (hs : SmallSignal L b) (hx : BroadEntry c L b x)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e) :
    ∀ᶠ n in atTop, ∃ g, BroadTrialGradient c (broadTrialEnergy S trial (L n)) (toEnergy c (x n)) g := by
  obtain ⟨B,hB⟩ := broad_trial_bank S trial hs.1 hFloor
  have hb := tendsto_nhds_of_tendsto_nhdsWithin hs.2
  obtain ⟨_,_,h⟩ := high_live_incident S trial windows hRate hW hs.1 hb hx hFloor hB
    (isCompact_singleton (x := (0:ℝ))) (singleton_nonempty _)
  let y n := toEnergy c (x n)
  have hy := (hx.labels hs.1 hb S.design.windows).1
  obtain ⟨M,_,hM⟩ := hy.bounded
  have hSize (m : ℕ) : subpower atTop L (fun n => xNorm m (y n)) 0 := by
    refine high_subpower_mono (high_subpower_const hs.1 (M m)) ?_
    filter_upwards [hM] with n hn
    rw [abs_of_nonneg (xNorm_nonneg _ _)]
    exact hn m
  obtain ⟨g,hg,_⟩ := h.gradient hs.1 (hy.smooth.mono fun _ hn => hn.1) hSize
  filter_upwards [hB,hg,hFloor,hy.smooth,hs.1.eventually_gt_atTop 0] with n hList hn hf hY hl
  have hd : 0 < L n*xNorm 0 (y n)^2 := (Real.rpow_pos_of_pos hl _).trans_le hf.2
  exact ⟨y n + g n, broad_trial_gradient_live S trial hl.le hY.1 hn.1 hd hList
    ⟨by linarith,by linarith⟩ hn.2.2⟩

/-- The low and live alternatives together cover every point of the unit ray. -/
theorem broad_trial_all (hs : SmallSignal L b) (hx : BroadEntry c L b x) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 1, ∃ g,
      BroadTrialGradient c (broadTrialEnergy S trial (L n)) (t • toEnergy c (x n)) g := by
  let P (n : ℕ) (y : Amp) := ∃ g,
    BroadTrialGradient c (broadTrialEnergy S trial (L n)) (toEnergy c y) g
  have hRay : ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 1, P n (t • x n) := by
    apply broad_trial_extract hW hs hx
    · intro φ y hφ hy hLow
      have hY (n : ℕ) : SmoothEnergy (toEnergy c (y n)) := fun m =>
        (newton_energy_label c m (hy.input.valid n) (hy.input.weighted n (m+1))).1
      exact (broad_trial_gradient_low S trial (hs.1.comp hφ.tendsto_atTop) hY hLow).mono
        fun _ hn => ⟨_,hn⟩
    · intro φ y hφ hy hFloor
      have hs' : SmallSignal (L ∘ φ) (b ∘ φ) :=
        ⟨hs.1.comp hφ.tendsto_atTop,hs.2.comp hφ.tendsto_atTop⟩
      exact broad_trial_high S trial windows hRate hW hs' hy hFloor
  filter_upwards [hRay] with n hn t ht
  have hScale : toEnergy c (t • x n) = t • toEnergy c (x n) :=
    funext fun k => smul_comm (Real.sqrt (c.hbar * ‖k‖)) t (x n k)
  rw [← hScale]
  exact hn t ht

/-- Select a gradient on the unit ray. At the endpoint use precisely
the representative supplied by the raw time insertion. -/
theorem broad_trial_ray (hs : SmallSignal L b) (hx : BroadEntry c L b x)
    {g₁ : ℕ → Amp}
    (hEnd : ∀ᶠ n in atTop, BroadTrialGradient c (broadTrialEnergy S trial (L n))
      (toEnergy c (x n)) (g₁ n)) :
    ∃ g : ℕ → ℝ → Amp, (∀ n, g n 1 = g₁ n) ∧
      ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 1,
        BroadTrialGradient c (broadTrialEnergy S trial (L n)) (t • toEnergy c (x n)) (g n t) := by
  classical
  let P (n : ℕ) (t : ℝ) := ∃ g,
    BroadTrialGradient c (broadTrialEnergy S trial (L n)) (t • toEnergy c (x n)) g
  have hRay := broad_trial_all S trial windows hRate hW hs hx
  let g (n : ℕ) (t : ℝ) :=
    if t = 1 then g₁ n else if h : P n t then h.choose else 0
  refine ⟨g,fun n => ite_eq_left rfl,?_⟩
  filter_upwards [hRay,hEnd] with n hn he t ht
  by_cases h : t = 1
  · simpa only [g,h,ite_true,one_smul] using he
  have h₁ : P n t := hn t ht
  simpa only [g,ite_eq_right h,dite_eq_left h₁] using h₁.choose_spec

end QG.Scalar.Dynamics.Radiation
