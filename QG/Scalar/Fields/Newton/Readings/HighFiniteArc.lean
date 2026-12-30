import QG.Scalar.Fields.Newton.Readings.HighArcAt
import QG.Scalar.Fields.Newton.Readings.HighFiniteContinuity
import QG.Scalar.Fields.Newton.Readings.HighFiniteSlope

/-! Extend a finite Hamiltonian flight by holding its energy amplitude
fixed at interior dates beyond the requested signed interval. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Geometry.Dirichlet Scattering QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- An interior extension of the solved path has global ordinary and
weighted label continuity. On the full signed target interval it keeps
the signed interaction slope and the first-label derivative. -/
theorem high_finite_arc (c : Constants) (L : ℝ) {H : ↥freeSpace → ℝ} {a : Amp → ℝ}
    {ρ τ T B : ℝ} {grad : Amp → Amp} {x : Amp} {y : ℝ → Amp}
    (hτ : 0 ≤ τ) (hτT : τ < T)
    (hH : NewtonKernelPair H)
    (hVal : ∀ {f : Amp}, Amplitude f → ∀ hf : X 2 (toEnergy c f),
      H (trialStrongPoint hf) = normAmp (toEnergy c f)^2 + a f)
    (hSolve : solves ρ grad (toEnergy c x) y T)
    (hx : Amplitude x) (hxOne : Amplitude (weightAmp (labelWeight 1) x))
    (hxEnergy : X 2 (toEnergy c x)) (hB : 0 ≤ B)
    (hGrad : ∀ t, |t| ≤ T → X 2 (grad (y t)) ∧ xNorm 2 (grad (y t)) ≤ B ∧
      ∀ u ∈ Ioc (0 : ℝ) 1, normAmp ((Metric.ball (0 : Space3) u).indicator (grad (y t))) ≤
        B * Real.sqrt u)
    (hRep : ∀ t, |t| ≤ T → newtonPoint (grad (y t)) = newtonGradient H (newtonPoint (y t))) :
    ∃ z : ℝ → Amp,
      (∀ s, |s| ≤ τ → z s = y s) ∧
      (∀ s, ∃ q, |q| ≤ (τ + T) / 2 ∧ z s = y q) ∧
      (∀ s, SmoothEnergy (z s) ∧ Amplitude (toAmp c (z s))) ∧
      (∀ s p, Amplitude (weightAmp (labelWeight p) (toAmp c (z s)))) ∧
      Continuous (fun s => ampLp (toAmp c (z s))) ∧
      (∀ p, Continuous (fun s => ampLp (weightAmp (labelWeight p) (toAmp c (z s))))) ∧
      ∀ s, |s| ≤ τ → HighArcAt c L z a s (newtonSignedLabel c (grad (z s) - z s)) := by
  have hT : 0 ≤ T := hτ.trans hτT.le
  obtain ⟨_, _, motion⟩ := newton_first_motion c hB
  have hMotion := motion hT hx hxOne le_rfl hxEnergy hSolve hGrad
  have hCont := high_finite_continuity c hT hSolve hx hxOne hxEnergy hB hGrad
  let U := (τ + T) / 2
  have hτU : τ < U := by dsimp [U]; linarith
  have hUT : U < T := by dsimp [U]; linarith
  have hU : 0 ≤ U := hτ.trans hτU.le
  let clamp (s : ℝ) := max (-U) (min U s)
  have hClamp (s : ℝ) : clamp s ∈ Icc (-U) U :=
    ⟨le_max_left _ _, max_le ((neg_nonpos.mpr hU).trans hU) (min_le_left _ _)⟩
  have hFix {s : ℝ} (hs : |s| ≤ U) : clamp s = s := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp hs
    change max (-U) (min U s) = s
    rw [min_eq_right hhi, max_eq_right hlo]
  have hInterior (s : ℝ) : |clamp s| < T := (abs_le.mpr (hClamp s)).trans_lt hUT
  have hClamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  let z (s : ℝ) := y (clamp s)
  have hEq (s : ℝ) (hs : |s| ≤ τ) : z s = y s := congrArg y (hFix (hs.trans hτU.le))
  have hSmooth (s : ℝ) : SmoothEnergy (z s) :=
    (hSolve.2 (clamp s) (abs_le.mp (hInterior s).le)).2.1
  have hValid (s : ℝ) : Amplitude (toAmp c (z s)) := (hMotion (clamp s) (hInterior s)).1
  have hWeighted (s : ℝ) (p : ℕ) : Amplitude (weightAmp (labelWeight p) (toAmp c (z s))) :=
    (hMotion (clamp s) (hInterior s)).2.1 p
  refine ⟨z, hEq, fun s => ⟨clamp s, abs_le.mpr (hClamp s), rfl⟩, fun s => ⟨hSmooth s, hValid s⟩,
    hWeighted, ?_, ?_, ?_⟩
  · have hLocal : ContinuousOn (fun q => ampLp (toAmp c (y q))) (Icc (-U) U) :=
      fun q hq => (hCont q ((abs_le.mpr hq).trans_lt hUT)).1.continuousWithinAt
    exact hLocal.comp_continuous hClamp_cont hClamp
  · intro p
    have hLocal : ContinuousOn (fun q => ampLp (weightAmp (labelWeight p) (toAmp c (y q))))
        (Icc (-U) U) :=
      fun q hq => ((hCont q ((abs_le.mpr hq).trans_lt hUT)).2 p).continuousWithinAt
    exact hLocal.comp_continuous hClamp_cont hClamp
  · intro s hs
    have hsT : |s| < T := hs.trans_lt hτT
    have hy : X 2 (y s) := (hSolve.2 s (abs_le.mp hsT.le)).2.1 2
    obtain ⟨hD, hSlope, hVelocity⟩ := high_finite_slope c L hH hVal hy (hMotion s hsT).1
      (hGrad s hsT.le).1 (hRep s hsT.le)
    have hNear : z =ᶠ[𝓝 s] y := by
      filter_upwards [continuous_abs.continuousAt.eventually_lt_const (hs.trans_lt hτU)] with q hq
      exact congrArg y (hFix hq.le)
    unfold HighArcAt
    rw [hEq s hs]
    refine ⟨hD, hSlope, ?_⟩
    have hv : highVelocity c L (y s) (newtonSignedLabel c (grad (y s) - y s)) =
        L • toAmp c (vectorField (grad (y s))) := hVelocity
    rw [hv]
    refine ((hMotion s hsT).2.2.2 L).congr_of_eventuallyEq ?_
    exact hNear.mono fun q hq => by simp only [broadLabel, hq]

end QG.Scalar.Fields
