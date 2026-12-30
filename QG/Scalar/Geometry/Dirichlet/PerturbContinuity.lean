import QG.Scalar.Geometry.Dirichlet.PerturbCoefficient
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Dependence of the Hessian coefficients on the finite field inputs. -/

noncomputable section
open Filter Matrix Set
open scoped Topology

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

private theorem det_continuous_of_entries {X : Type*} [TopologicalSpace X] {A : X → Mat3}
    (hA : ∀ i j, Continuous (fun x => A x i j)) : Continuous (fun x => (A x).det) := by
  simp only [Matrix.det_apply']
  exact continuous_finsetSum _ fun σ _ =>
    continuous_const.mul (continuous_finsetProd _ fun i _ => hA (σ i) i)

private theorem paramPlaneDet_continuous : Continuous paramPlaneDet := by
  unfold paramPlaneDet
  apply det_continuous_of_entries
  intro i j
  simp only [DensityValues.ofCoords, DensityValues.shiftBy, one_smul, valuesOfJet]
  change Continuous (fun p : ParamPlane =>
    p.2.1.1 i j + paramPlaneJet p (.inl (false,none)) * kr i j)
  unfold paramPlaneJet
  change Continuous (fun p : ParamPlane =>
    p.2.1.1 i j + (p.1.1 * p.2.2.2.1 (.inl (false,none)) +
      p.1.2 * p.2.2.2.2 (.inl (false,none))) * kr i j)
  fun_prop

private def tDir : ParamPlane := ((1,0),0)
private def sDir : ParamPlane := ((0,1),0)

private def partialS (c : Constants) (p : ParamPlane) : ℝ :=
  fderiv ℝ (paramPlaneDensity c) p sDir

private def partialTS (c : Constants) (p : ParamPlane) : ℝ :=
  fderiv ℝ (fderiv ℝ (paramPlaneDensity c)) p tDir sDir

private theorem partialTS_continuousAt (c : Constants) {p : ParamPlane} (hp : 0 < paramPlaneDet p) :
    ContinuousAt (partialTS c) p := by
  have hf := (paramPlaneDensity_smooth c p hp (n := 2)).fderiv_right (m := 1) (by norm_num)
  have hg := hf.fderiv_right (m := 0) (by norm_num)
  exact (hg.continuousAt.clm_apply continuousAt_const).clm_apply continuousAt_const

private theorem partialTS_eq_mixed (c : Constants) (X : PlaneInputs)
    (hp : 0 < paramPlaneDet ((0,0),X)) :
    partialTS c ((0,0),X) =
      deriv (fun t : ℝ => deriv (fun s : ℝ => paramPlaneDensity c ((t,s),X)) 0) 0 := by
  have hn : ∀ᶠ t : ℝ in 𝓝 0, 0 < paramPlaneDet ((t,0),X) := by
    have hcont : Continuous (fun t : ℝ => paramPlaneDet ((t,0),X)) :=
      paramPlaneDet_continuous.comp' ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    exact (isOpen_lt continuous_const hcont).mem_nhds hp
  have hInner :
      (fun t : ℝ => deriv (fun s : ℝ => paramPlaneDensity c ((t,s),X)) 0) =ᶠ[𝓝 0]
      (fun t : ℝ => partialS c ((t,0),X)) := by
    filter_upwards [hn] with t ht
    have hline : HasDerivAt (fun s : ℝ => (((t,s),X) : ParamPlane)) sDir 0 :=
      ((hasDerivAt_const 0 t).prodMk (hasDerivAt_id' 0)).prodMk (hasDerivAt_const 0 X)
    have hf := (paramPlaneDensity_smooth c ((t,0),X) ht (n := 1)).differentiableAt_one.hasFDerivAt
    exact (hf.comp_hasDerivAt_of_eq _ hline rfl).deriv
  have hline : HasDerivAt (fun t : ℝ => (((t,0),X) : ParamPlane)) tDir 0 :=
    ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 (0 : ℝ))).prodMk (hasDerivAt_const 0 X)
  have hf := (paramPlaneDensity_smooth c ((0,0),X) hp (n := 2)).fderiv_right (m := 1) (by norm_num)
  have hout := (hf.differentiableAt_one.hasFDerivAt.comp_hasDerivAt_of_eq _ hline rfl).clm_apply
    (hasDerivAt_const 0 sDir)
  have he : deriv (fun t : ℝ => partialS c ((t,0),X)) 0 = partialTS c ((0,0),X) := by
    simpa only [partialS, partialTS, Function.comp_apply, map_zero, add_zero] using hout.deriv
  exact he.symm.trans hInner.deriv_eq.symm

theorem valueCoord_det_continuous : Continuous (fun Z : ValueCoordinates => (DensityValues.ofCoords Z).metric.det) :=
  det_continuous_of_entries fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)

theorem densityJetCoefficient_continuousAt_coords (c : Constants)
    (Z : ValueCoordinates × RateCoordinates) (hp : 0 < (DensityValues.ofCoords Z.1).metric.det)
    (i j : AuxiliaryJet) :
    ContinuousAt (fun z : ValueCoordinates × RateCoordinates =>
      densityJetCoefficient c (DensityValues.ofCoords z.1) (DensityRates.ofCoords z.2) i j) Z := by
  let g (z : ValueCoordinates × RateCoordinates) : ParamPlane := ((0,0),(z.1,z.2,unitJet i,unitJet j))
  have hg : Continuous g :=
    continuous_const.prodMk (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hd (z : ValueCoordinates × RateCoordinates) (hz : 0 < (DensityValues.ofCoords z.1).metric.det) :
      0 < paramPlaneDet (g z) := by
    simpa only [g, paramPlaneDet, paramPlaneJet, zero_smul, add_zero, zeroJet_metric] using hz
  have hcont := (partialTS_continuousAt c (hd Z hp)).comp_of_eq (hg.continuousAt (x := Z)) rfl
  apply hcont.congr
  have hpos : ∀ᶠ z in 𝓝 Z, 0 < (DensityValues.ofCoords z.1).metric.det :=
    (isOpen_lt continuous_const (valueCoord_det_continuous.comp continuous_fst)).mem_nhds hp
  filter_upwards [hpos] with z hz
  exact (partialTS_eq_mixed c (g z).2 (hd z hz)).trans
    (coefficient_eq_mixed c (DensityValues.ofCoords z.1) (DensityRates.ofCoords z.2) hz i j).symm

end QG.Scalar.Geometry
