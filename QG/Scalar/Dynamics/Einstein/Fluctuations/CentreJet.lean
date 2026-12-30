import QG.Scalar.Dynamics.Einstein.Fluctuations.BoundedKick
import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleLabelOps
import QG.Scalar.Dynamics.Einstein.Fluctuations.KickPolynomial

/-! Carry the two fitted variations through the displaced shear. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {L : ℕ → ℝ} {f : ℕ → ℝ → Amp}

theorem ScaleLabelJet.centre (h : ScaleLabelJet L f) (hL : Tendsto L atTop atTop)
    (A : Shear c) : ScaleLabelJet L (fun n t => scaleKickCentre A (L n) (f n t)) := by
  have hValid := h.valid
  obtain ⟨hf,d,e,r,hd,he,hr⟩ := h
  let D (n : ℕ) (a : Amp) := scaleKickCentre A (L n) a - a
  let B (n : ℕ) (a b : Amp) := D n (a+b) - D n a - D n b
  let q (n : ℕ) (t : ℝ) := e n + t • r n t
  let z (n : ℕ) (t : ℝ) := r n t + B n (f n 0) (r n t) + B n (d n) (q n t) + t • D n (q n t)
  have hCross {u v : ℕ → Amp} (hu : ScaleLabel L u) (hv : ScaleLabel L v) :
      ScaleLabel L (fun n => B n (u n) (v n)) :=
    ((((hu.add hL hv).drift hL A).sub hL (hu.drift hL A)).sub hL (hv.drift hL A))
  refine ⟨?_,_,_,z,hd.add hL (hCross hf hd),(he.add hL (hCross hf he)).add hL (hd.drift hL A),?_⟩
  · simpa only [sub_add_cancel] using (hf.drift hL A).add hL hf
  filter_upwards [hL.eventually_gt_atTop 0,hf.valid,hd.valid,he.valid,hr,hValid]
    with n hl hn h₁ h₂ h₃ hv
  have hRem := bounded_kick_remainder A hl hn h₁ h₂
    (z := r n) (h₃.1.mono fun _ h => ⟨h.1,h.2.1⟩) h₃.2
  have hBound : (∀ᶠ t in 𝓝 (0 : ℝ), Amplitude (z n t) ∧
      ∀ j, Amplitude (weightAmp (labelWeight j) (z n t))) ∧
      ∀ j, ∃ M ≥ (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ), normAmp (weightAmp (labelWeight j) (z n t)) ≤ M := by
    simpa only [z,B,D,q,scaleKickCentre,dite_eq_left hl] using hRem
  refine ⟨?_,hBound.2⟩
  filter_upwards [h₃.1,hv,hBound.1] with t ht ha hb
  refine ⟨hb.1,hb.2,?_⟩
  have hPoly := amplitude_add (amplitude_add (amplitude_add hn.1 (line_valid h₁.1 t))
    (line_valid h₂.1 (t^2))) (line_valid ht.1 (t^3))
  refine (scale_kick_congr A hl ha hPoly ht.2.2).1.trans ?_
  simpa only [z,B,D,q,scaleKickCentre,dite_eq_left hl] using
    kick_label_polynomial A hl hn.1 h₁.1 h₂.1 ht.1 t

end QG.Scalar.Fields
