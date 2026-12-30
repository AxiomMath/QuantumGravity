import QG.Scalar.Dynamics.Radiation.Trials.BroadArcGuard
import QG.Scalar.Dynamics.Radiation.Shares.BroadFrequencyTurn
import QG.Scalar.Dynamics.Radiation.Shares.ClosingListBroadFrequencyFloor

/-! A common guard for the energy clocks of both opening arcs. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory (newton_energy_label)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- A small signal eventually has laboratory energy at most its scale. -/
theorem BroadEntry.active_upper {c : Constants} {L b : ℕ → ℝ} {x : ℕ → Amp}
    (hs : SmallSignal L b) (hx : BroadEntry c L b x) :
    ∀ᶠ n in atTop, L n*xNorm 0 (toEnergy c (x n))^2 ≤ L n := by
  have hb : Tendsto b atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hs.2
  obtain ⟨D, _, hSize⟩ := hx.input.size 1
  have hSmall : Tendsto (fun n => (Real.sqrt c.hbar * D) * |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using hb.abs.const_mul (Real.sqrt c.hbar * D)
  filter_upwards [hSize, hSmall.eventually_le_const zero_lt_one, hs.1.eventually_ge_atTop 0]
    with n hSizeₙ hSmallₙ hLₙ
  have hNorm : xNorm 0 (toEnergy c (x n)) ≤ 1 := calc
    _ ≤ Real.sqrt c.hbar * normAmp (weightAmp (labelWeight 1) (x n)) :=
      (newton_energy_label c 0 (hx.input.valid n) (hx.input.weighted n 1)).2
    _ ≤ Real.sqrt c.hbar * (D * |b n|) :=
      mul_le_mul_of_nonneg_left hSizeₙ (Real.sqrt_nonneg _)
    _ = (Real.sqrt c.hbar * D) * |b n| := (mul_assoc _ _ _).symm
    _ ≤ 1 := hSmallₙ
  have hNonneg : 0 ≤ xNorm 0 (toEnergy c (x n)) := Real.sqrt_nonneg _
  have hSquare := pow_le_pow_left₀ hNonneg hNorm 2
  exact (mul_le_mul_of_nonneg_left hSquare hLₙ).trans_eq (by rw [one_pow, mul_one])

/-- The original entrance clock controls both opening arcs throughout
their signed time windows, including the intermediate endpoint. -/
theorem broad_arc_guard_pair {c : Constants} {W : Windows} {N j₀ : ℕ}
    {C : WickVertexCubeFamily N} {w : SplittingWindows N c} {δ a : ℝ} {j : ℕ → ℕ}
    {L b : ℕ → ℝ} {x : ℕ → Amp} {f g : ℕ → ℝ → Amp}
    (hf : OpeningArc C w δ a j false L x f)
    (hg : OpeningArc C w δ a j true L (fun n => f n 1) g)
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a)
    (hs : SmallSignal L b) (hW : TrialOnsets W) (hx : BroadEntry c L b x)
    (hLarge : BroadFrequencyLarge W L x)
    (hMeet : ∀ᶠ n in atTop,
      let d := L n*xNorm 0 (toEnergy c (x n))^2
      d/4 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 4*d) :
    ∀ᶠ n in atTop,
      let l := L n
      let d := l*xNorm 0 (toEnergy c (x n))^2
      l^(99/100 : ℝ) ≤ d ∧ d ≤ l ∧ d/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, |l*xNorm 0 (toEnergy c (f n t))^2-d| ≤ d/4000 ∧
        |l*xNorm 0 (toEnergy c (g n t))^2-d| ≤ d/4000 := by
  have hUpper := hx.active_upper hs
  have hRadius : ∀ᶠ n in atTop, c.mass*r (j n) ≤ 8*L n := by
    filter_upwards [hMeet, hUpper, hs.1.eventually_ge_atTop 0] with n hm hu hl
    exact hm.2.trans (by linarith only [hu, hl])
  obtain ⟨hA, hj⟩ := broad_meeting_upper (c := c) hRadius
  have hε : (0 : ℝ) < 1/20000 := by norm_num
  filter_upwards [hLarge.floor hs hW hx, hUpper, hMeet, hs.1.eventually_ge_atTop 0,
    broad_arc_guard hf hw hδ ha hs.1 hA hj hε, broad_arc_guard hg hw hδ ha hs.1 hA hj hε]
    with n hFloor hUpperₙ hMeetₙ hLₙ hFirst hSecond
  intro l d
  let p (z : Amp) := l*xNorm 0 (toEnergy c z)^2
  have hd : 0 ≤ d := mul_nonneg hLₙ (sq_nonneg _)
  have hScale (u v : Amp) (h : |xNorm 0 (toEnergy c u)^2 - xNorm 0 (toEnergy c v)^2| ≤
      (1/20000 : ℝ)*xNorm 0 (toEnergy c v)^2) :
      |p u-p v| ≤ (1/20000 : ℝ)*p v := by
    dsimp only [p]
    rw [← mul_sub, abs_mul, abs_of_nonneg hLₙ]
    exact (mul_le_mul_of_nonneg_left h hLₙ).trans_eq (by ring)
  have hDrift₁ (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      |p (f n t)-d| ≤ (1/20000 : ℝ)*d := hScale _ _ (hFirst t ht).2
  have hDriftEnd := hDrift₁ 1 (by norm_num)
  have hMid : p (f n 1) ≤ 2*d := by
    linarith only [(abs_le.mp hDriftEnd).2, hd]
  refine ⟨hFloor.2, hUpperₙ, ?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · exact (show d/8 ≤ d/4 by linarith only [hd]).trans hMeetₙ.1
  · exact hMeetₙ.2.trans (by linarith only [hd])
  · exact (hDrift₁ t ht).trans (by linarith only [hd])
  · have hDrift₂ := hScale _ _ (hSecond t ht).2
    change |p (g n t)-d| ≤ d/4000
    exact (abs_sub_le (p (g n t)) (p (f n 1)) d).trans
      (by linarith only [hDrift₂, hDriftEnd, hMid, hd])

end QG.Scalar.Dynamics.Radiation
