import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseArcQuadratic
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseEnergyLabel
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseTurnCut

/-! Convert both moving turns to the physical energy representatives.
The first variation agrees exactly at zero strength, including the
shear and its inverse. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open Canonical.BH.RegularFlow (coordinates)
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {w : Realized c} {A : Shear c} {S : Sectors w.H}
    {U : Unitary w.H w.H} {G L b : ℕ → ℝ} {x y p : ℕ → ℝ → Amp}

private theorem response_curve_valid (hx : ResponseCurve G x)
    (hb : ∀ᶠ n in atTop, |b n| < responseWidth (G n)) :
    ∀ᶠ n in atTop, ∀ᶠ t in 𝓝 (0:ℝ), Amplitude (x n (b n+t)) := by
  filter_upwards [hx.regular,hb] with n hn h
  have hShift : Tendsto (fun t : ℝ => b n+t) (𝓝 0) (𝓝 (b n)) := by
    simpa only [add_zero] using
      (show Tendsto (fun t : ℝ => b n+t) (𝓝 0) (𝓝 (b n+0)) from
        continuousAt_const.add continuousAt_id)
  exact (hShift.eventually (response_near h)).mono fun _ ht => (hn _ ht).1

theorem ResponseQuadratic.energy (h : ResponseQuadratic x y) (c : Constants)
    (hx : ResponseCurve G x) (hy : ResponseCurve G y)
    (hb : ∀ᶠ n in atTop, |b n| < responseWidth (G n)) :
    ∀ᶠ n in atTop, b n = 0 → ∃ C : ℝ, ∀ᶠ t in 𝓝 (0:ℝ),
      ‖coordinates 0 (toEnergy c (y n (b n+t))) - coordinates 0 (toEnergy c (x n (b n+t)))‖ ≤
        C * t^2 := by
  filter_upwards [h,hx.regular,hy.regular,hb] with n ⟨K,hK⟩ ha hd hb' h₀
  rw [h₀] at hb'
  refine ⟨Real.sqrt c.hbar * K,?_⟩
  filter_upwards [response_near hb',hK] with t ht hk
  rw [h₀,zero_add,mul_assoc]
  exact (response_energy_sub c (hd t ht).1 (ha t ht).1 ((hd t ht).2 1).1
    ((ha t ht).2 1).1).trans (mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg _))

theorem response_curve_forward (hx : ResponseCurve G x)
    (ha : ResponseCurve G (fun n u => scaleKickCentre A (L n) (x n u)))
    (hp : ResponseCurve G p) (h : ResponseQuadratic x p) (hL : Tendsto L atTop atTop)
    (hb : ∀ᶠ n in atTop, |b n| < responseWidth (G n))
    (hU : ResponseTurn w S U L (fun n t => scaleKickCentre A (L n) (x n (b n+t)))
      (fun n t => p n (b n+t))) :
    ResponseInnerCut w A S U L b (fun n t => toEnergy c (x n (b n+t)))
      (fun n t => toEnergy c (p n (b n+t))) := by
  refine hU.forward (h.energy c hx hp hb)
    (((response_curve_valid ha hb).and (response_curve_valid hp hb)).mono fun _ hn =>
      hn.1.and hn.2) ?_ (.of_forall fun _ => .of_forall fun _ => (toAmp_toEnergy c _).symm)
  filter_upwards [hL.eventually_gt_atTop 0,response_curve_valid hx hb] with n hl hv
  filter_upwards [hv] with t ht
  have he := (toAmp_toEnergy c (x n (b n+t))).symm
  exact (scale_kick_congr A hl ht ((amplitude_congr he).mp ht) he).1

theorem response_curve_backward (hp : ResponseCurve G p) (hx : ResponseCurve G x)
    (hy : ResponseCurve G (fun n u => responseUndo A (L n) (x n u)))
    (h : ResponseQuadratic p (fun n u => responseUndo A (L n) (x n u)))
    (hb : ∀ᶠ n in atTop, |b n| < responseWidth (G n))
    (hU : ResponseTurn w S U.symm L (fun n t => p n (b n+t)) (fun n t => x n (b n+t))) :
    ResponseInnerCut w A S U L b (fun n t => toEnergy c (responseUndo A (L n) (x n (b n+t))))
      (fun n t => toEnergy c (p n (b n+t))) := by
  refine hU.backward ?_
    (((response_curve_valid hp hb).and (response_curve_valid hx hb)).mono fun _ hn =>
      hn.1.and hn.2) (.of_forall fun _ => .of_forall fun _ => (toAmp_toEnergy c _).symm)
    (.of_forall fun _ => .of_forall fun _ => toAmp_toEnergy c _)
  filter_upwards [h.energy c hp hy hb] with n hn h₀
  obtain ⟨K,hK⟩ := hn h₀
  refine ⟨K,?_⟩
  filter_upwards [hK] with t ht
  rw [norm_sub_rev]
  exact ht

end QG.Scalar.Dynamics.Einstein
