import QG.Scalar.Measurements.Stations.Waves.StationWaveBallIntegral
import QG.Scalar.Geometry.Dirichlet.Fourier
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The squared mass and real pairing of the moving Fourier restriction. -/

noncomputable section

open Set Metric MeasureTheory
open QG.ScalarModel (Space3)
open QG.Scalar.Geometry (FourierLp)
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

local notation "Radial" => Lp ℂ 2 (volume : Measure ℝ)

local instance stationWaveBallPairFourierLp : InnerProductSpace ℝ FourierLp := InnerProductSpace.complexToReal
local instance stationWaveBallPairRadial : InnerProductSpace ℝ Radial := InnerProductSpace.complexToReal

theorem stationWaveBallPair (T : FourierLp →L[ℝ] Radial) (u : FourierLp) :
    ∃ f : Space3 → FourierLp,
      (∀ y, ⇑(f y) =ᵐ[volume] (closedBall y 1).indicator (⇑u)) ∧
      AEStronglyMeasurable (fun y => ‖f y‖) volume ∧
      Integrable (fun y => ‖f y‖ ^ 2) ∧
      (∫ y, ‖f y‖ ^ 2) = volume.real (closedBall (0:Space3) 1) * ‖u‖ ^ 2 ∧
      Integrable (fun y => (⟪T (f y),T u⟫_ℂ).re) ∧
      (∫ y, (⟪T (f y),T u⟫_ℂ).re) = volume.real (closedBall (0:Space3) 1) * ‖T u‖^2 := by
  let cut (y : Space3) := (closedBall y 1).indicator (⇑u)
  have hCut (y : Space3) : MemLp (cut y) 2 volume :=
    (Lp.memLp u).indicator measurableSet_closedBall.nullMeasurableSet
  let f (y : Space3) : FourierLp := (hCut y).toLp (cut y)
  have hRep (y : Space3) : ⇑(f y) =ᵐ[volume] cut y := (hCut y).coeFn_toLp
  have hInner (a v : FourierLp) : (⟪a,v⟫_ℂ).re = ∫ k, (⟪a k,v k⟫_ℂ).re := by
    rw [L2.inner_def]
    exact (integral_re (L2.integrable_inner (𝕜 := ℂ) a v)).symm
  have hSquare (a : FourierLp) : ‖a‖ ^ 2 = ∫ k, ‖a k‖ ^ 2 := by
    calc
      ‖a‖ ^ 2 = (⟪a,a⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) a
      _ = ∫ k, (⟪a k,a k⟫_ℂ).re := hInner a a
      _ = ∫ k, ‖a k‖ ^ 2 := by
        exact integral_congr_ae (ae_of_all _ fun k => (norm_sq_eq_re_inner (𝕜 := ℂ) (a k)).symm)
  have hBallSquare (y : Space3) : ‖f y‖ ^ 2 = ∫ k in closedBall y 1, ‖u k‖ ^ 2 := by
    rw [hSquare, ← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards [hRep y] with k hk
    rw [hk]
    by_cases h : k ∈ closedBall y 1
    · simp only [cut, indicator_of_mem h]
    · simp [cut, indicator_of_notMem h]
  have hNormInt : Integrable (fun k : Space3 => ‖u k‖ ^ 2) :=
    (Lp.memLp u).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hMass := stationWaveBallIntegral _ hNormInt
  dsimp only at hMass
  simp_rw [← hBallSquare, ← hSquare u] at hMass
  have hMeas : AEStronglyMeasurable (fun y => ‖f y‖) volume := by
    simpa only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)] using
      Real.continuous_sqrt.comp_aestronglyMeasurable hMass.1.aestronglyMeasurable
  let v := T.adjoint (T u)
  let p (k : Space3) : ℝ := (⟪u k,v k⟫_ℂ).re
  have hAdj (a : FourierLp) : (⟪T a,T u⟫_ℂ).re = (⟪a,v⟫_ℂ).re :=
    (T.adjoint_inner_right a (T u)).symm
  have hBallPair (y : Space3) : (⟪T (f y),T u⟫_ℂ).re = ∫ k in closedBall y 1, p k := by
    rw [hAdj, hInner, ← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards [hRep y] with k hk
    rw [hk]
    by_cases h : k ∈ closedBall y 1
    · simp only [cut, indicator_of_mem h, p]
    · simp [cut, indicator_of_notMem h]
  have hFull : (∫ k, p k) = ‖T u‖ ^ 2 := by
    change (∫ k, (⟪u k,v k⟫_ℂ).re) = ‖T u‖ ^ 2
    rw [← hInner u, ← hAdj]
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (T u)).symm
  have hp : Integrable p := (L2.integrable_inner (𝕜 := ℂ) u v).re
  have hPair := stationWaveBallIntegral p hp
  dsimp only at hPair
  simp_rw [← hBallPair, hFull] at hPair
  exact ⟨f,hRep,hMeas,hMass.1,hMass.2,hPair.1,hPair.2⟩

end QG.Scalar.Measurements.Stations
