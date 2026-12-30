import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadVisibleColumn
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadColumnHit
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadVisibleHit
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadMeetingStage
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadDirectLower

/-! The lower square, energy and visibility tests on one laboratory vector. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open Recognition QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSubtraction (middle)
open QG.Scalar.Laboratory (NewtonHitSupport)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000


/-- Simultaneous approximation at every meeting dyad, without any
bound on the number of legs below its visible band. The individual
energy cutoff and the large-leg energy cap survive the projection. -/
theorem BroadInputs.visible_middle {c : Constants} {W : Windows} {L b R D : ℕ → ℝ}
    {x : ℕ → Amp} {v : ℕ → completedHilbert.E}
    (h : BroadInputs (base c) L R D v) (hL : Tendsto L atTop atTop)
    (hb : Tendsto b atTop (𝓝 0)) (hx : BroadEntry c L b x)
    (hW : TrialOnsets W) (hLarge : BroadFrequencyLarge W L x)
    (hd : ∀ᶠ n in atTop, let d := L n * xNorm 0 (toEnergy c (x n))^2
      L n^(99/100:ℝ)/4 ≤ d ∧ d ≤ 2*L n)
    (first : ℕ) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
      let d := L n * xNorm 0 (toEnergy c (x n))^2
      ∀ j, d/8 ≤ c.mass * r j → c.mass * r j ≤ 8*d →
      let stage := fun i => W.stage (r i)
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ L n^(-p)*D n ∧ ‖z‖ ≤ D n ∧
        BroadHighCap (base c) ((L n)^(1/100:ℝ)/L n) ((L n)^(1/100:ℝ)*R n/L n) z ∧
        (∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          (freeTotal c.hbar k).1 ∈ Icc (d-L n^(9/10:ℝ)) (d+L n^(9/10:ℝ)) ∧
          (∀ i, c.hbar*‖k i‖ ≤ L n^(-(57/100):ℝ))) ∧
        outerSubtractionProjection completedSectors c first (r j) ((stage j:ℝ)^(-3/4:ℝ)) z = z ∧
        middle c first stage j z = z ∧ NewtonHitSupport c j z := by
  let d (n : ℕ) := L n * xNorm 0 (toEnergy c (x n))^2
  let stage := fun i => W.stage (r i)
  have hFloor := broad_meeting_stage c hW (d := d) hL (hd.mono fun _ h => h.1)
  have hdTop : Tendsto d atTop atTop := tendsto_atTop_mono' atTop (hFloor.mono fun _ h => h.1)
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 98/100)).comp hL)
  obtain ⟨j₀,hChoose⟩ := eventually_atTop.mp (broad_visible_middle c first stage)
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hp' := add_pos hp zero_lt_one
  filter_upwards [hL.eventually_ge_atTop 3,hd,hFloor,hdTop.eventually_gt_atTop (8*(c.mass*r j₀)),
    h.visible_column hL (hx.labels hL hb W).1 hp',
    hLarge.lower_band hL hb hx (K := 4) (by norm_num) h hp',
    hL.eventually (broad_visible_column_hit c)] with n hl hn hf hd' hv hw hit
  intro u _ j hLow hHigh _
  have hj : j₀ ≤ j := by
    by_contra! hEarly
    have hSmall := mul_le_mul_of_nonneg_left
      (show r j ≤ r j₀ from pow_le_pow_right₀ (by norm_num) hEarly.le) hm.le
    change d n/8 ≤ c.mass * r j at hLow
    linarith only [hSmall,hLow,hd']
  obtain ⟨z,hz,hzD,hCap,hSupport⟩ := hv
  obtain ⟨w,hw,hSquare⟩ := hw
  obtain ⟨a,ha,haz,hCap',hWave⟩ :=
    hit hf.1 hn.2 hLow hHigh hz hw hCap hSupport hSquare
  have hD := (norm_nonneg z).trans hzD
  refine ⟨a,ha.trans ?_,haz.trans hzD,hCap',?_,hChoose j hj ?_⟩
  · have hl₀ : 0 < L n := (by norm_num : (0:ℝ) < 3).trans_le hl
    calc
      _ ≤ L n * (L n^(-(p+1)) * D n) :=
        mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by rw [← mul_assoc,mul_comm (L n),← Real.rpow_add_one hl₀.ne',
        show -(p+1)+1 = -p by ring]
  · intro m
    filter_upwards [hWave m] with k hk hne
    exact ⟨(hk hne).1,(hk hne).2.1⟩
  · intro m
    filter_upwards [hWave m] with k hk hne
    obtain ⟨hE,hV,hSoft,hSq⟩ := (hk hne).2.2
    have hGap := (hf.2 (r j) hLow).2.1
    exact ⟨hE,hV,hSoft,lt_trans (by simpa only [neg_div] using hGap) hSq⟩

end QG.Scalar.Dynamics.Radiation
