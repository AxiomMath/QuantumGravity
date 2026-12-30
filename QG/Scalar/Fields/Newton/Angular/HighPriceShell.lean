import QG.Scalar.Fields.Newton.Readings.HighPhasePrice
import QG.Scalar.Laboratory.Newton.Flow.NewtonFinitePath
import QG.Scalar.Laboratory.Newton.Flow.NewtonInversePath
import QG.Scalar.Laboratory.Newton.Flow.NewtonLowDuality

/-! Physical gradient bounds along the finite solved path. -/

noncomputable section

open Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Scattering Geometry.Dirichlet
open QG.Scalar.Geometry (xNorm_le_coordinates)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private abbrev E := ↥freeSpace

/-- The fixed-scale bounds for the full Hamiltonian give both the order-two
gradient bound and its low-frequency shell bound on the extended path. -/
theorem HighPhasePrice.shell {H : E → ℝ} {r τ : ℝ}
    (h : HighPhasePrice {z : E | ‖z‖ ≤ r} H) (c : Constants)
    {x : Amp} {grad : Amp → Amp} {y : ℝ → Amp}
    (hτ : 0 ≤ τ) (hx : Amplitude x) (hw : Amplitude (weightAmp (labelWeight 0) x))
    (hz : X 2 (toEnergy c x)) (hPath : NewtonFinitePath H r τ (toEnergy c x) y grad) :
    ∃ T > τ, solves (r + 1) grad (toEnergy c x) y T ∧
      (∀ s, |s| ≤ T → xNorm 2 (y s) < r) ∧
      ∃ B ≥ (0 : ℝ), ∀ s, |s| ≤ T → X 2 (grad (y s)) ∧ xNorm 2 (grad (y s)) ≤ B ∧
        ∀ u ∈ Ioc (0 : ℝ) 1,
          normAmp ((Metric.ball (0 : Space3) u).indicator (grad (y s))) ≤ B * Real.sqrt u := by
  obtain ⟨hPair, _, C, hC, hBound, hLow⟩ := h
  obtain ⟨T, hT, hSolve, hInside⟩ := hPath.extend
  let U := Real.sqrt (Fintype.card Component) * C
  have hU : 0 ≤ U := mul_nonneg (Real.sqrt_nonneg _) hC
  have hy (s : ℝ) (hs : |s| ≤ T) : X 2 (y s) := (hSolve.2 s (abs_le.mp hs)).2.1 2
  have hPhase (s : ℝ) (hs : |s| ≤ T) : ‖newtonPoint (y s)‖ ≤ r :=
    (newton_point_norm_le (hy s hs)).trans (hInside s hs).le
  have hGradBound (s : ℝ) (hs : |s| ≤ T) : xNorm 2 (grad (y s)) ≤ U := by
    obtain ⟨hg, he⟩ := hPath.gradient s
    have hNorm : ‖newtonPoint (grad (y s))‖ ≤ C := by
      rw [he]
      exact (hBound (newtonPoint (y s)) (hPhase s hs)).2.1
    rw [newton_point_eq hg] at hNorm
    exact (xNorm_le_coordinates hg).trans (mul_le_mul_of_nonneg_left hNorm (Real.sqrt_nonneg _))
  obtain ⟨hInitial, hInitialBound⟩ := newton_inverse_frequency c hx hw
  have hInv := newton_inverse_path hSolve (hτ.trans hT.le) hU hz hInitial hInitialBound
    (fun s hs => ⟨(hPath.gradient s).1,
      (amplitude_norm_of_X (hPath.gradient s).1).2.trans (hGradBound s hs)⟩)
  let R := Real.sqrt c.hbar * normAmp (weightAmp (labelWeight 0) x) + U * T
  let B := max U (C * (1 + R))
  refine ⟨T, hT, hSolve, hInside, B, hU.trans (le_max_left _ _), ?_⟩
  intro s hs
  obtain ⟨hg, he⟩ := hPath.gradient s
  obtain ⟨hInverse, hInverseBound⟩ := hInv s hs
  have hInverseUniform : normAmp (weightAmp newtonInverseFrequency (y s)) ≤ R :=
    hInverseBound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hU))
  have hLowBound : C * (1 + normAmp (weightAmp newtonInverseFrequency (y s))) ≤ B :=
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hInverseUniform) hC).trans (le_max_right _ _)
  refine ⟨hg, (hGradBound s hs).trans (le_max_left _ _), ?_⟩
  intro u hu
  refine newton_low_duality hg (mul_nonneg (hU.trans (le_max_left _ _)) (Real.sqrt_nonneg u)) ?_
  intro v hv hSupp
  rw [he, ← (hPair (newtonPoint (y s))).fderiv]
  calc
    _ ≤ C * newtonLowPrice u (y s) v :=
      (hLow hu (hy s hs) hInverse hv hSupp (hPhase s hs)).2
    _ = C * (1 + normAmp (weightAmp newtonInverseFrequency (y s))) *
        Real.sqrt u * normAmp v := by unfold newtonLowPrice; ring
    _ ≤ B * Real.sqrt u * normAmp v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLowBound (Real.sqrt_nonneg u))
        (Real.sqrt_nonneg _)

end QG.Scalar.Fields
