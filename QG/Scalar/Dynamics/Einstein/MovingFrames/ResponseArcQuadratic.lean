import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseArcCurve

/-! At the vacuum the unprofiled turn has the identity linear
coefficient. The estimate is local at each actual scale. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open QG.Scalar.Laboratory (newton_lower_label)
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget

set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {w : SplittingWindows N c}
    {C : WickVertexCubeFamily N} {I : ℕ → Finset ℕ} {L G : ℕ → ℝ}
    {x y z : ℕ → ℝ → Amp} {f : ℕ → ℝ → ℝ → Amp}

def ResponseQuadratic (x y : ℕ → ℝ → Amp) : Prop :=
  ∀ᶠ n in atTop, ∃ K : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ),
    normAmp (weightAmp (labelWeight 1) (y n t - x n t)) ≤ K * t^2

theorem ResponseQuadratic.trans (h : ResponseQuadratic x y) (g : ResponseQuadratic y z)
    (hG : ∀ n, 1 ≤ G n) (hx : ResponseCurve G x) (hy : ResponseCurve G y) (hz : ResponseCurve G z) :
    ResponseQuadratic x z := by
  filter_upwards [h,g,hx.regular,hy.regular,hz.regular] with n ⟨P,hP⟩ ⟨Q,hQ⟩ h₁ h₂ h₃
  refine ⟨Q+P,?_⟩
  have hu : |(0:ℝ)| < responseWidth (G n) := by rw [abs_zero]; exact response_width_pos (hG n)
  filter_upwards [hP,hQ,response_near hu] with t hp hq ht
  rw [weightAmp_sub] at hp hq ⊢
  rw [add_mul,← sub_add_sub_cancel _ (weightAmp (labelWeight 1) (y n t)) _]
  exact (normAmp_add_bound (amplitude_sub ((h₃ t ht).2 1).1 ((h₂ t ht).2 1).1)
    (amplitude_sub ((h₂ t ht).2 1).1 ((h₁ t ht).2 1).1)).trans (add_le_add hq hp)

theorem ResponseArc.quadratic (h : ResponseArc C w W I L x f)
    (hw : Scheduled W j₀ w) (hL : Tendsto L atTop atTop) {s : ℝ} (hs : s ∈ Icc (-1:ℝ) 1) :
    ResponseQuadratic x (fun n u => f n u s) := by
  obtain ⟨D,hD,hEntry⟩ := h.entry.price 2
  filter_upwards [h.motion,h.entry.regular,hEntry,h.equation hw hL (m := 2) le_rfl]
    with n ⟨_,hn⟩ hReg hp ⟨B,_,hEq⟩
  let K := ‖B‖ * (2*D)^2
  have hK : 0 ≤ K := by unfold K; positivity
  have h₀ : |(0:ℝ)| < responseWidth (responseRoot W (L n)) := by
    rw [abs_zero]
    exact response_width_pos (response_root_one W _)
  refine ⟨K,?_⟩
  filter_upwards [response_near h₀] with t ht
  let y := fun r => responseLabel 2 (f n t r)
  obtain ⟨_,hMotion⟩ := hEq t ht
  have hVelocity (r : ℝ) (hr : r ∈ Icc (-1:ℝ) 1) :
      ‖deriv y r‖ ≤ K * t^2 := by
    have hd : HasDerivAt y (B (y r) (y r)) r := (hMotion r hr).2
    have hsize : ‖y r‖ ≤ 2 * (D * |t|) :=
      (hMotion r hr).1.trans (mul_le_mul_of_nonneg_left (hp t ht).value (by norm_num))
    rw [hd.deriv]
    exact (B.le_of_opNorm₂_le_of_le le_rfl hsize hsize).trans_eq (by
      unfold K
      rw [← sq_abs t]
      ring)
  have hd (r : ℝ) (hr : r ∈ Icc (-1:ℝ) 1) : DifferentiableAt ℝ y r :=
    (hMotion r hr).2.differentiableAt
  have hMean := Convex.norm_image_sub_le_of_norm_deriv_le hd hVelocity
    (convex_Icc (-1:ℝ) 1) (show (0:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num) hs
  have hShift : ‖y s - y 0‖ ≤ K * t^2 :=
    hMean.trans (mul_le_of_le_one_right (mul_nonneg hK (sq_nonneg _))
      (by simpa only [sub_zero,Real.norm_eq_abs] using abs_le.mpr hs))
  obtain ⟨hf,start,hW,_⟩ := hn t ht
  have ha := (hReg t ht).1
  have hb := ((hReg t ht).2 2).1
  have hab : Amplitude (weightAmp (labelWeight 2) (f n t s - x n t)) := by
    rw [weightAmp_sub]
    exact amplitude_sub (hW s 2) hb
  refine (newton_lower_label (by decide : 1 ≤ 2) (amplitude_sub (hf s) ha) hab).2.trans ?_
  rw [← ampLp_norm hab,weightAmp_sub,ampLp_sub (hW s 2) hb,← start]
  exact hShift

end QG.Scalar.Dynamics.Einstein
