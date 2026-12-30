import QG.Scalar.Dynamics.Einstein.Transport.OrbitPass
import QG.Scalar.Dynamics.Einstein.Transport.OrbitFrequencySplit
import QG.Scalar.Dynamics.Einstein.Transport.OrbitArcGuard

/-! Both unit-strength opening arcs share the entrance energy window. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- Construct the two arcs and control their energy throughout the signed time interval. -/
theorem orbit_arc_pair {c : Constants} {W : Windows} {N j₀ : ℕ}
    (C : WickVertexCubeFamily N) {w : SplittingWindows N c} {δ a : ℝ} {j : ℕ → ℕ}
    {L : ℕ → ℝ} {x : ℕ → Amp}
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a)
    (hL : Tendsto L atTop atTop) (hW : TrialOnsets W) (hx : BroadEntry c L (fun _ => 1) x)
    (hLarge : BroadFrequencyLarge W L x)
    (hUpper : ∀ᶠ n in atTop, xNorm 0 (toEnergy c (x n)) ≤ 1)
    (hMeet : ∀ᶠ n in atTop,
      let d := L n*xNorm 0 (toEnergy c (x n))^2
      d/4 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 4*d) :
    ∃ f g : ℕ → ℝ → Amp, OrbitArc C w δ a j false L x f ∧
      OrbitArc C w δ a j true L (fun n => f n 1) g ∧
      ∀ᶠ n in atTop,
        let l := L n
        let d := l*xNorm 0 (toEnergy c (x n))^2
        l^(99/100 : ℝ) ≤ d ∧ d ≤ l ∧ d/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d ∧
        ∀ t ∈ Icc (-1 : ℝ) 1, |l*xNorm 0 (toEnergy c (f n t))^2-d| ≤ d/4000 ∧
          |l*xNorm 0 (toEnergy c (g n t))^2-d| ≤ d/4000 := by
  let d (n : ℕ) := L n*xNorm 0 (toEnergy c (x n))^2
  have hWindow : ∀ᶠ n in atTop,
      d n ≤ L n ∧ d n/8 ≤ c.mass*r (j n) ∧ c.mass*r (j n) ≤ 8*d n := by
    filter_upwards [hUpper, hMeet, hL.eventually_ge_atTop 0] with n hBound hNear hl
    have hd : 0 ≤ d n := mul_nonneg hl (sq_nonneg _)
    have hNorm : 0 ≤ xNorm 0 (toEnergy c (x n)) := Real.sqrt_nonneg _
    have hSquare := pow_le_pow_left₀ hNorm hBound 2
    refine ⟨?_, (show d n/8 ≤ d n/4 by linarith only [hd]).trans hNear.1,
      hNear.2.trans (by linarith only [hd])⟩
    simpa only [d, one_pow, mul_one] using mul_le_mul_of_nonneg_left hSquare hl
  have hRadius : ∀ᶠ n in atTop, c.mass*r (j n) ≤ 8*L n :=
    hWindow.mono fun _ h => h.2.2.trans (mul_le_mul_of_nonneg_left h.1 (by norm_num))
  obtain ⟨hB, hj⟩ := broad_meeting_upper (c := c) hRadius
  obtain ⟨y, pass⟩ := orbit_pass C hw hδ ha true hL hB hj hx
  obtain ⟨f, g, hf, hg, _⟩ := pass
  change OrbitArc C w δ a j true L (fun n => f n 1) g at hg
  refine ⟨f, g, hf, hg, ?_⟩
  have hε : (0 : ℝ) < 1/20000 := by norm_num
  filter_upwards [orbit_frequency_floor hLarge hL hW hx, hWindow, hL.eventually_ge_atTop 0,
    hf.guard hw hδ ha hL hB hj hε, hg.guard hw hδ ha hL hB hj hε]
    with n hFloor hWindow hl hFirst hSecond
  intro l d
  let energy (u : Amp) := l*xNorm 0 (toEnergy c u)^2
  have hd : 0 ≤ d := mul_nonneg hl (sq_nonneg _)
  have hScale (u v : Amp) (h : |xNorm 0 (toEnergy c u)^2 - xNorm 0 (toEnergy c v)^2| ≤
      (1/20000 : ℝ)*xNorm 0 (toEnergy c v)^2) :
      |energy u-energy v| ≤ (1/20000 : ℝ)*energy v := by
    dsimp only [energy]
    rw [← mul_sub, abs_mul, abs_of_nonneg hl]
    exact (mul_le_mul_of_nonneg_left h hl).trans_eq (by ring)
  have hDrift (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      |energy (f n t)-d| ≤ (1/20000 : ℝ)*d := hScale _ _ (hFirst t ht).2
  have hEnd := hDrift 1 (by norm_num)
  have hMid : energy (f n 1) ≤ 2*d := by
    linarith only [(abs_le.mp hEnd).2, hd]
  refine ⟨hFloor.2, hWindow.1, hWindow.2.1, hWindow.2.2, fun t ht => ⟨?_, ?_⟩⟩
  · exact (hDrift t ht).trans (by linarith only [hd])
  · have hDrift₂ := hScale _ _ (hSecond t ht).2
    change |energy (g n t)-d| ≤ d/4000
    exact (abs_sub_le (energy (g n t)) (energy (f n 1)) d).trans
      (by linarith only [hDrift₂, hEnd, hMid, hd])

end QG.Scalar.Dynamics.Einstein
