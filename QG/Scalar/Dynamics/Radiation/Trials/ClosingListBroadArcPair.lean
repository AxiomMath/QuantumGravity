import QG.Scalar.Dynamics.Radiation.Profiles.BroadProfilePass
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadArcGuardPair

/-! The two opening arcs at positive time with a common entrance clock. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Construct both opening arcs and retain the guard on each trajectory. -/
theorem broad_arc_pair {c : Constants} {W : Windows} {N j₀ : ℕ}
    (C : WickVertexCubeFamily N) {w : SplittingWindows N c} {δ a : ℝ} {j : ℕ → ℕ}
    {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a)
    (hs : SmallSignal L b) (hW : TrialOnsets W) (hx : BroadEntry c L b x)
    (hLarge : BroadFrequencyLarge W L x)
    (hMeet : ∀ᶠ n in atTop,
      let d := L n*xNorm 0 (toEnergy c (x n))^2
      d/4 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 4*d) :
    ∃ f g : ℕ → ℝ → Amp, OpeningArc C w δ a j false L x f ∧
      OpeningArc C w δ a j true L (fun n => f n 1) g ∧
      ∀ᶠ n in atTop,
        let l := L n
        let d := l*xNorm 0 (toEnergy c (x n))^2
        l^(99/100 : ℝ) ≤ d ∧ d ≤ l ∧ d/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, |l*xNorm 0 (toEnergy c (f n t))^2-d| ≤ d/4000 ∧
          |l*xNorm 0 (toEnergy c (g n t))^2-d| ≤ d/4000 := by
  let d (n : ℕ) := L n*xNorm 0 (toEnergy c (x n))^2
  have hb : Tendsto b atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hs.2
  have hu : ∀ᶠ n in atTop, d n ≤ 1*L n := by
    simpa only [d, one_mul] using hx.active_upper hs
  have hm : ∀ᶠ n in atTop, d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n := by
    filter_upwards [hMeet, hs.1.eventually_ge_atTop 0] with n hMeetₙ hLₙ
    have hd : 0 ≤ d n := mul_nonneg hLₙ (sq_nonneg _)
    exact ⟨(show d n/8 ≤ d n/4 by linarith only [hd]).trans hMeetₙ.1,
      hMeetₙ.2.trans (by linarith only [hd])⟩
  obtain ⟨_, f, g, hf, hg, _⟩ := broad_profile_pass C hw hδ ha true hs.1 hb
    (B := 1) zero_lt_one hu hm hx
  exact ⟨f, g, hf, hg, broad_arc_guard_pair hf hg hw hδ ha hs hW hx hLarge hMeet⟩

end QG.Scalar.Dynamics.Radiation
