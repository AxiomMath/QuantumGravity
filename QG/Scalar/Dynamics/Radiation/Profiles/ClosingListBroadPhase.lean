import QG.Boson.AmpSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-! A phase primitive for a continuous scalar rate on the signed time segment. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson

set_option autoImplicit false

theorem broad_phase {α : ℝ → ℝ} {f g : ℝ → Amp} (t : ℝ)
    (hα : ContinuousOn α (uIcc 0 t))
    (hf : ∀ s ∈ uIcc 0 t, Amplitude (f s))
    (hg : ∀ s ∈ uIcc 0 t, Amplitude (g s))
    (hF : ContinuousOn (fun s => ampLp (f s)) (uIcc 0 t))
    (hG : ContinuousOn (fun s => ampLp (g s)) (uIcc 0 t)) :
    ∃ θ : ℝ → ℝ, θ 0 = 0 ∧ ∀ s ∈ uIcc 0 t,
      HasDerivAt θ (α s - (pairAmp (f s) (g s)).im) s := by
  have hInner : ContinuousOn (fun s => (⟪ampLp (f s), ampLp (g s)⟫_ℂ).im) (uIcc 0 t) :=
    Complex.continuous_im.comp_continuousOn (hF.inner hG)
  have hPair : ContinuousOn (fun s => (pairAmp (f s) (g s)).im) (uIcc 0 t) := by
    refine hInner.congr fun s hs => ?_
    exact (congrArg Complex.im (ampLp_inner (hf s hs) (hg s hs))).symm
  let rate (s : ℝ) := α s - (pairAmp (f s) (g s)).im
  have hRate : ContinuousOn rate (uIcc 0 t) := hα.sub hPair
  let clamp : ℝ → uIcc 0 t := projIcc (min 0 t) (max 0 t) min_le_max
  let extended (s : ℝ) := rate (clamp s).1
  have hExtended : Continuous extended :=
    hRate.comp_continuous (continuous_subtype_val.comp (continuous_projIcc : Continuous clamp))
      (fun s => (clamp s).2)
  refine ⟨fun s => ∫ r in (0 : ℝ)..s, extended r, by simp, fun s hs => ?_⟩
  have hClamp : clamp s = ⟨s, hs⟩ := projIcc_of_mem _ hs
  have hValue : extended s = α s - (pairAmp (f s) (g s)).im := by
    simp only [extended, hClamp, rate]
  rw [← hValue]
  exact intervalIntegral.integral_hasDerivAt_right (hExtended.intervalIntegrable _ _)
    hExtended.aestronglyMeasurable.stronglyMeasurableAtFilter hExtended.continuousAt

end QG.Scalar.Dynamics.Radiation
