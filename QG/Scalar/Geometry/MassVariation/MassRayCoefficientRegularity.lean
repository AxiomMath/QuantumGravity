import QG.Scalar.Geometry.Dirichlet.PerturbContinuity
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth dependence of the exact auxiliary Hessian entries on the
physical finite jet, wherever the spatial metric has positive determinant. -/

noncomputable section
open Set Filter Matrix
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

open private partialTS partialTS_eq_mixed tDir sDir from QG.Scalar.Geometry.Dirichlet.PerturbContinuity

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

/-- At positive determinant the actual coefficient has every finite
order of continuous derivatives with respect to the physical value
and first-order rate coordinates. -/
theorem densityJetCoefficient_contDiffAt_coords (c : Constants)
    (Z : ValueCoordinates × RateCoordinates) (hp : 0 < (DensityValues.ofCoords Z.1).metric.det)
    (i j : AuxiliaryJet) (n : ℕ) :
    ContDiffAt ℝ n (fun z : ValueCoordinates × RateCoordinates =>
      densityJetCoefficient c (DensityValues.ofCoords z.1) (DensityRates.ofCoords z.2) i j) Z := by
  let g (z : ValueCoordinates × RateCoordinates) : ParamPlane := ((0,0),(z.1,z.2,unitJet i,unitJet j))
  have hg : ContDiffAt ℝ n g Z :=
    contDiffAt_const.prodMk (contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_const))
  have hd (z : ValueCoordinates × RateCoordinates) (hz : 0 < (DensityValues.ofCoords z.1).metric.det) :
      0 < paramPlaneDet (g z) := by
    simpa only [g, paramPlaneDet, paramPlaneJet, zero_smul, add_zero, zeroJet_metric] using hz
  have h1 := (paramPlaneDensity_smooth c (g Z) (hd Z hp) (n := (n+2 : ℕ))).fderiv_right
    (m := (n+1 : ℕ)) (by exact_mod_cast (le_refl (n+2)))
  have h2 := h1.fderiv_right (m := (n : ℕ)) (by exact_mod_cast (le_refl (n+1)))
  have h3 : ContDiffAt ℝ n (partialTS c) (g Z) :=
    (h2.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  apply (h3.comp Z hg).congr_of_eventuallyEq
  have hpos : ∀ᶠ z in 𝓝 Z, 0 < (DensityValues.ofCoords z.1).metric.det :=
    (isOpen_lt continuous_const (valueCoord_det_continuous.comp continuous_fst)).mem_nhds hp
  filter_upwards [hpos] with z hz
  exact (coefficient_eq_mixed c (DensityValues.ofCoords z.1) (DensityRates.ofCoords z.2) hz i j).trans
    (partialTS_eq_mixed c (g z).2 (hd z hz)).symm

end QG.Scalar.Geometry.Dirichlet
