import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadSoftArc
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeBroadSoftSpeed
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadArcIntegral

/-! The first weighted drift of a small opening arc. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)

set_option autoImplicit false

theorem broad_soft_first {c : Constants} {N j₀ : ℕ} {W : Windows} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {δ a : ℝ} {j : ℕ → ℕ} {z : Bool} {L b : ℕ → ℝ}
    {x : ℕ → Amp} {f : ℕ → ℝ → Amp} (h : OpeningArc C w δ a j z L x f)
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a) (hx : BroadEntry c L b x)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3 : ℝ) ≤ (L n)^(98/100 : ℝ)) (hL : Tendsto L atTop atTop) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (-1 : ℝ) 1,
      normAmp (weightAmp (labelWeight 2) (f n t - f n 0)) ≤
        K * ((1 + (W.stage ((L n)^5) : ℝ))^(1/8 : ℝ) * (b n)^2) := by
  obtain ⟨A, _, hSize⟩ := hx.input.size 2
  refine ⟨(2*A)^2, sq_nonneg _, ?_⟩
  filter_upwards [broad_soft_arc h hw hδ ha hx hsmall hm,
    hL.eventually (broad_soft_speed_polar C hw 2), h.growth 2, hSize]
    with n ⟨hl, I, _, hMotion⟩ hPolar hGrowth hSize
  let S := (1 + (W.stage ((L n)^5) : ℝ))^(1/8 : ℝ)
  let D := (2*A)^2 * (S*(b n)^2)
  have hl₀ := zero_lt_one.trans_le hl
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hwZero : weightAmp (labelWeight 2) (0 : Amp) = 0 := by
    funext k
    exact smul_zero _
  have hZero : Amplitude (weightAmp (labelWeight 2) (0 : Amp)) := hwZero.symm ▸ zero_amplitude
  suffices hArc : ∀ t ∈ Icc (-1 : ℝ) 1,
      normAmp (weightAmp (labelWeight 2) (f n t - f n 0 - (t/L n) • (0 : Amp))) ≤ D by
    simpa only [smul_zero, sub_zero, D, S] using hArc
  refine broad_arc_integral 2 hl₀ hD (f n) hZero (fun t => h.weighted n t 2) ?_
  intro t ht
  let g := middleSpeed C w I hl (h.valid n t)
  refine ⟨g, (middle_support C w I hl (h.valid n t)).2.1 2, hMotion t ht 2, ?_⟩
  rw [sub_zero]
  have hNorm : normAmp (weightAmp (labelWeight 2) (f n t)) ≤ (2*A)*|b n| :=
    (hGrowth t ht).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hSize (by norm_num))
  have hSpeed := middle_speed_price C w I hl 2 (mul_nonneg hl₀.le hS) (hPolar I hl)
    (h.valid n t) (h.weighted n t 2) (h.weighted n t 2)
  calc
    _ ≤ L n*S*normAmp (weightAmp (labelWeight 2) (f n t)) *
        normAmp (weightAmp (labelWeight 2) (f n t)) := hSpeed
    _ = (L n*S)*normAmp (weightAmp (labelWeight 2) (f n t))^2 := by rw [pow_two, mul_assoc]
    _ ≤ (L n*S)*(((2*A)*|b n|)^2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm 2) (mul_nonneg hl₀.le hS)
    _ = L n*D := by
      dsimp only [D]
      rw [mul_pow, sq_abs]
      ring

end QG.Scalar.Dynamics.Radiation
