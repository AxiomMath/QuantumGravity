import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Real radial L² paths as complex radial L² paths for Fourier analysis. -/

open Filter MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Pointwise inclusion of real values is a real-linear radial L² isometry. -/
noncomputable def stationWaveComplex :
    Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure ℝ) where
  toLinearMap := Complex.ofRealCLM.compLpₗ 2 volume
  norm_map' f := by
    change ‖Complex.ofRealCLM.compLp f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx
    rw [hx, Complex.ofRealCLM_apply, Complex.norm_real]

theorem stationWaveComplex_apply (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ⇑(stationWaveComplex f) =ᵐ[volume] fun x => (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLp f

/-- The inclusion commutes with each strong time derivative of a finite-order path. -/
theorem stationWaveComplex_jets {d : ℕ} {f : ℝ → Lp ℝ 2 (volume : Measure ℝ)}
    (hf : ContDiff ℝ (↑d : WithTop ℕ∞) f) :
    ContDiff ℝ (↑d : WithTop ℕ∞) (stationWaveComplex ∘ f) ∧
      ∀ j ≤ d, iteratedDeriv j (stationWaveComplex ∘ f) = stationWaveComplex ∘ iteratedDeriv j f := by
  let L := stationWaveComplex.toContinuousLinearMap
  refine ⟨L.contDiff.comp hf, ?_⟩
  intro j hj
  funext s
  change iteratedDeriv j (L ∘ f) s = L (iteratedDeriv j f s)
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left hf.contDiffAt (by exact_mod_cast hj)]
  rfl

end QG.Scalar.Measurements.Stations
