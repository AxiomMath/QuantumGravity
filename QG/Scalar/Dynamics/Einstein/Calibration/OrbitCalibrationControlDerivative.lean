import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationControl
import QG.Scalar.Fields.Operators.MarkedMovingDisplacement
import Mathlib.Analysis.Calculus.MeanValue

/-! Scalar mean-value estimates for weighted tests and their
consequence for differentiation in weighted Fourier L². -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open private weightAmp_real_smul ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false

local notation "E" => (screenSpace : Type)

/-- Integrating the tested derivative bound controls the increment
over an interval with either orientation. -/
theorem orbit_control_increment {W : Space3 → ℝ} {R s t : ℝ} {f g : ℝ → E}
    (hf : ∀ u ∈ uIcc s t, HasDerivAt f (g u) u)
    (hg : ∀ u ∈ uIcc s t, OrbitControl W (g u) R) :
    OrbitControl W (f t - f s) (R * |t - s|) := by
  intro z hz h
  let L : E →L[ℝ] ℝ := innerSL ℝ (orbitPoint h)
  have hL (x : E) : L x = ⟪x, orbitPoint h⟫_ℝ := by
    change ⟪orbitPoint h, x⟫_ℝ = _
    exact real_inner_comm x (orbitPoint h)
  have hD (u : ℝ) (hu : u ∈ uIcc s t) :
      HasDerivWithinAt (fun r => L (f r)) (L (g u)) (uIcc s t) u :=
    (L.hasFDerivAt.comp_hasDerivAt u (hf u hu)).hasDerivWithinAt
  have hBound (u : ℝ) (hu : u ∈ uIcc s t) : ‖L (g u)‖ ≤ R * normAmp z := by
    rw [hL, Real.norm_eq_abs]
    exact hg u hu z hz h
  have hInc := (convex_uIcc (𝕜 := ℝ) s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    hD hBound left_mem_uIcc right_mem_uIcc
  rw [← map_sub, hL, Real.norm_eq_abs, Real.norm_eq_abs] at hInc
  exact hInc.trans_eq (by ring)

private theorem orbit_control_rep_sub (x y : E) :
    frameRep (x - y) =ᵐ[volume] frameRep x - frameRep y := by
  filter_upwards [Lp.coeFn_sub (x : RealFrameAmbient) (y : RealFrameAmbient)] with k hk
  exact congrArg WithLp.ofLp hk

private theorem orbit_control_ampLp_remainder (W : Space3 → ℝ) (a : ℝ) (x y v : E)
    (hx : Amplitude (weightAmp W (frameRep x))) (hy : Amplitude (weightAmp W (frameRep y)))
    (hv : Amplitude (weightAmp W (frameRep v)))
    (hr : Amplitude (weightAmp W (frameRep (x - y - a • v)))) :
    ampLp (weightAmp W (frameRep (x - y - a • v))) =
      ampLp (weightAmp W (frameRep x)) - ampLp (weightAmp W (frameRep y)) -
        a • ampLp (weightAmp W (frameRep v)) := by
  have hS : frameRep (a • v) =ᵐ[volume] a • frameRep v := frameRep_smul (a : ℂ) v
  have he := (orbit_control_rep_sub (x - y) (a • v)).trans ((orbit_control_rep_sub x y).sub hS)
  have heW := he.mono fun k hk => congrArg (fun u => (W k : ℂ) • u) hk
  have hWeight : weightAmp W (frameRep (x - y - a • v)) =ᵐ[volume]
      weightAmp W (frameRep x) - weightAmp W (frameRep y) - a • weightAmp W (frameRep v) := by
    rw [← weightAmp_real_smul, ← weightAmp_sub, ← weightAmp_sub]
    exact heW
  rw [ampLp_congr hr (amplitude_sub (amplitude_sub hx hy) (Fields.line_valid hv a)) hWeight,
    ampLp_sub (amplitude_sub hx hy) (Fields.line_valid hv a), ampLp_sub hx hy,
    ampLp_real_smul hv a]

/-- If the derivative is continuous at the base time in the weighted
tests, the weighted amplitude path has the corresponding strong derivative. -/
theorem orbit_control_weighted_deriv {W : Space3 → ℝ} (hW : Measurable W)
    {s : ℝ} {f g : ℝ → E}
    (hDeriv : ∀ᶠ u in 𝓝 s, HasDerivAt f (g u) u)
    (hControl : ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝 s, OrbitControl W (g u - g s) ε)
    (hf : ∀ u, Amplitude (weightAmp W (frameRep (f u))))
    (hg : Amplitude (weightAmp W (frameRep (g s)))) :
    HasDerivAt (fun u => ampLp (weightAmp W (frameRep (f u))))
      (ampLp (weightAmp W (frameRep (g s)))) s := by
  apply hasDerivAt_iff_isLittleO.mpr
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp (hDeriv.and (hControl ε hε))
  filter_upwards [Metric.ball_mem_nhds s hδ] with t ht
  have hSegment : uIcc s t ⊆ Metric.ball s δ := by
    intro u hu
    rw [Metric.mem_ball, Real.dist_eq] at ht ⊢
    exact (abs_sub_left_of_mem_uIcc hu).trans_lt ht
  let q (u : ℝ) := f u - u • g s
  have hQ (u : ℝ) (hu : u ∈ uIcc s t) : HasDerivAt q (g u - g s) u := by
    simpa only [q, one_smul] using
      (hBall (hSegment hu)).1.fun_sub ((hasDerivAt_id' u).smul_const (g s))
  have hInc := orbit_control_increment hQ (fun u hu => (hBall (hSegment hu)).2)
  have hEq : q t - q s = f t - f s - (t - s) • g s := by
    dsimp only [q]
    have hScale : (t - s) • g s = t • g s - s • g s := sub_smul t s (g s)
    calc
      _ = f t - f s - (t • g s - s • g s) := by abel
      _ = _ := congrArg (fun x : E => f t - f s - x) hScale.symm
  rw [hEq] at hInc
  obtain ⟨hValid, hNorm⟩ :=
    (orbit_control_iff hW _ (mul_nonneg hε.le (abs_nonneg _))).mp hInc
  change ‖ampLp (weightAmp W (frameRep (f t))) - ampLp (weightAmp W (frameRep (f s))) -
    (t - s) • ampLp (weightAmp W (frameRep (g s)))‖ ≤ ε * ‖t - s‖
  have hAmp := orbit_control_ampLp_remainder W (t - s) (f t) (f s) (g s) (hf t) (hf s) hg hValid
  calc
    _ = normAmp (weightAmp W (frameRep (f t - f s - (t - s) • g s))) :=
      (congrArg norm hAmp).symm.trans (ampLp_norm hValid)
    _ ≤ ε * |t - s| := hNorm
    _ = _ := congrArg (fun r : ℝ => ε * r) (Real.norm_eq_abs (t - s)).symm

end QG.Scalar.Dynamics.Einstein
