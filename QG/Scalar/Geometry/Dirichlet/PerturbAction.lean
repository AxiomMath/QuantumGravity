import QG.Scalar.Geometry.Dirichlet.PerturbJet
import QG.Scalar.Geometry.Dirichlet.PerturbPlane
import QG.Scalar.Geometry.Dirichlet.PerturbIntegration

/-! Exact mixed canonical Hessians as integrals of their finite-jet coefficients. -/

noncomputable section
open Matrix MeasureTheory Filter Set
open scoped Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

abbrev TestPlane := (ℝ × ℝ) × Space3

def baseDensityValues (c : Constants) (y : Amp) (a : Aux) : Space3 → DensityValues :=
  densityValues c (Energy.data y) (Energy.potentials a) (Energy.multipliers a)

def baseDensityRates (c : Constants) (y : Amp) (a : Aux) : Space3 → DensityRates :=
  densityRates c (Energy.data y) (Energy.potentials a) (Energy.multipliers a)

def planeJet (v w : Aux) (p : TestPlane) : AuxiliaryJetSpace :=
  p.1.1 • auxiliaryJetAt v p.2 + p.1.2 • auxiliaryJetAt w p.2

private theorem baseRates_continuous {c : Constants} {y : Amp} {a : Aux} (hr : Energy.RegularPoint c y a)
    (hy : SmoothEnergy y) (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f) :
    (∀ k i j, Continuous (fun x => (baseDensityRates c y a x).metricGrad k i j)) ∧
    (∀ i j, Continuous (fun x => (baseDensityRates c y a x).momentum i j)) ∧
    Continuous (fun x => (baseDensityRates c y a x).scalarMomentum) ∧
    (∀ i, Continuous (fun x => (baseDensityRates c y a x).scalarGrad i)) ∧
    (∀ i, Continuous (fun x => (baseDensityRates c y a x).lapseGrad i)) ∧
    (∀ i j, Continuous (fun x => (baseDensityRates c y a x).shiftGrad i j)) := by
  refine ⟨?_, fun i j => (hr.momentum i j).continuous, (Energy.velocity_smooth hy sc).continuous, ?_, ?_, ?_⟩
  · intro k i j
    exact (partialD_smooth (m := 1) (hr.metric i j) k).continuous
  · intro i
    exact (partialD_smooth (m := 1) (Energy.position_smooth hy sc) i).continuous
  · intro i
    exact (partialD_smooth (m := 1) (ha _ (auxiliarySlot_mem a (true, none))) i).continuous
  · intro i j
    exact (partialD_smooth (m := 1) (ha _ (auxiliarySlot_mem a (true, some j))) i).continuous

private theorem auxiliaryJet_continuous {v : Aux} (hv : QG.ScalarModel.variation v) (i : AuxiliaryJet) :
    Continuous (auxiliaryJet v i) := by
  rcases i with i | ⟨i,k⟩
  · exact ((hv _ (auxiliarySlot_mem v i)).2 1).continuous
  · exact (partialD_smooth (m := 1) ((hv _ (auxiliarySlot_mem v i)).2 2) k).continuous

theorem densityPlane_rep {c : Constants} {y : Amp} {a v w : Aux}
    (h : Energy.Stationary c y 0 a) (hr : Energy.RegularPoint c y a)
    (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) (p : TestPlane) :
    firstAuxDensity c y (a + p.1.1 • v + p.1.2 • w) p.2 =
      densityAtJet c (baseDensityValues c y a p.2) (baseDensityRates c y a p.2) (planeJet v w p) :=
  firstAuxDensity_eq_densityAtJet c (Energy.data y) a v w p.2 p.1.1 p.1.2
    (fun f hf => ((h.regular f hf).1 1).differentiable one_ne_zero p.2)
    (fun f hf => ((hv f hf).2 1).differentiable one_ne_zero p.2)
    (fun f hf => ((hw f hf).2 1).differentiable one_ne_zero p.2)
    (fun i j => (hr.metric i j).differentiable (by norm_num) p.2)

theorem densityPlane_metric {c : Constants} {y : Amp} {a v w : Aux} (p : TestPlane) :
    ((baseDensityValues c y a p.2).shiftBy (valuesOfJet (planeJet v w p)) 1).metric =
      spatialMetric c y (a + p.1.1 • v + p.1.2 • w) p.2 := by
  change _ = (densityValues c (Energy.data y) (Energy.potentials (a + p.1.1 • v + p.1.2 • w))
    (Energy.multipliers (a + p.1.1 • v + p.1.2 • w)) p.2).metric
  simp only [planeJet, valuesOfJet_shiftBy, valuesOfJet_at, densityValues_affine, baseDensityValues]

end QG.Scalar.Geometry

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Canonical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1500000

abbrev ValueCoordinates := (Axis → Axis → ℝ) × ℝ × (Axis → ℝ)
abbrev RateCoordinates := (Axis → Axis → Axis → ℝ) × (Axis → Axis → ℝ) × ℝ ×
  (Axis → ℝ) × (Axis → ℝ) × (Axis → Axis → ℝ)

def DensityValues.coords (H : DensityValues) : ValueCoordinates :=
  (H.metric, H.lapseCorrection, H.shift)

def DensityRates.coords (D : DensityRates) : RateCoordinates :=
  (D.metricGrad, D.momentum, D.scalarMomentum, D.scalarGrad, D.lapseGrad, D.shiftGrad)

def DensityValues.ofCoords (H : ValueCoordinates) : DensityValues :=
  ⟨H.1, H.2.1, H.2.2⟩

def DensityRates.ofCoords (D : RateCoordinates) : DensityRates :=
  ⟨D.1, D.2.1, D.2.2.1, D.2.2.2.1, D.2.2.2.2.1, D.2.2.2.2.2⟩

abbrev PlaneInputs := ValueCoordinates × RateCoordinates × AuxiliaryJetSpace × AuxiliaryJetSpace
abbrev ParamPlane := (ℝ × ℝ) × PlaneInputs

def planeInputs (c : Constants) (y : Amp) (a v w : Aux) (x : Space3) : PlaneInputs :=
  ((baseDensityValues c y a x).coords, (baseDensityRates c y a x).coords,
    auxiliaryJetAt v x, auxiliaryJetAt w x)

def paramPlaneJet (p : ParamPlane) : AuxiliaryJetSpace :=
  p.1.1 • p.2.2.2.1 + p.1.2 • p.2.2.2.2

def paramPlaneDensity (c : Constants) (p : ParamPlane) : ℝ :=
  densityAtJet c (DensityValues.ofCoords p.2.1) (DensityRates.ofCoords p.2.2.1) (paramPlaneJet p)

def paramPlaneDet (p : ParamPlane) : ℝ :=
  (((DensityValues.ofCoords p.2.1).shiftBy (valuesOfJet (paramPlaneJet p)) 1).metric).det

theorem paramPlaneDensity_smooth (c : Constants) (p : ParamPlane) (h : 0 < paramPlaneDet p)
    {n : WithTop ℕ∞} : ContDiffAt ℝ n (paramPlaneDensity c) p := by
  have hc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ParamPlane → Axis → F}
      (hf : ContDiff ℝ n f) (i : Axis) : ContDiff ℝ n (fun q => f q i) :=
    ((ContinuousLinearMap.proj (R := ℝ) i) : (Axis → F) →L[ℝ] F).contDiff.comp hf
  have hH : ContDiff ℝ n (fun q : ParamPlane => q.2.1) := contDiff_snd.fst
  have hD : ContDiff ℝ n (fun q : ParamPlane => q.2.2.1) := contDiff_snd.snd.fst
  have hvalues : DensityValuesSmoothAt (fun q : ParamPlane => DensityValues.ofCoords q.2.1) n p := by
    constructor
    · intro i j
      exact (hc (hc hH.fst i) j).contDiffAt
    · exact hH.snd.fst.contDiffAt
    · intro i
      exact (hc hH.snd.snd i).contDiffAt
  have hrates : DensityRatesSmoothAt (fun q : ParamPlane => DensityRates.ofCoords q.2.2.1) n p := by
    constructor
    · intro k i j
      exact (hc (hc (hc hD.fst k) i) j).contDiffAt
    · intro i j
      exact (hc (hc hD.snd.fst i) j).contDiffAt
    · exact hD.snd.snd.fst.contDiffAt
    · intro i
      exact (hc hD.snd.snd.snd.fst i).contDiffAt
    · intro i
      exact (hc hD.snd.snd.snd.snd.fst i).contDiffAt
    · intro i j
      exact (hc (hc hD.snd.snd.snd.snd.snd i) j).contDiffAt
  have hjet (i : AuxiliaryJet) : ContDiffAt ℝ n (fun q : ParamPlane => paramPlaneJet q i) p := by
    have hJ : ContDiff ℝ n (fun q : ParamPlane => paramPlaneJet q) := by
      unfold paramPlaneJet
      fun_prop
    exact (((ContinuousLinearMap.proj (R := ℝ) i) :
      AuxiliaryJetSpace →L[ℝ] ℝ).contDiff.comp hJ).contDiffAt
  exact densityAtJet_smooth_family c hvalues hrates hjet h

theorem planeInputs_continuous {c : Constants} {y : Amp} {a v w : Aux}
    (hr : Energy.RegularPoint c y a) (hy : SmoothEnergy y)
    (ha : ∀ f ∈ auxFields a, ContDiff ℝ 2 f) (hv : QG.ScalarModel.variation v) (hw : QG.ScalarModel.variation w) :
    Continuous (planeInputs c y a v w) := by
  have hmetric : Continuous (fun x => ((baseDensityValues c y a x).metric : Axis → Axis → ℝ)) :=
    continuous_pi fun i => continuous_pi fun j => (hr.metric i j).continuous
  have hlapse : Continuous (fun x => (baseDensityValues c y a x).lapseCorrection) := hr.n.continuous
  have hshift : Continuous (fun x => (baseDensityValues c y a x).shift) :=
    continuous_pi fun i => (hr.v i).continuous
  obtain ⟨hgrad, hmomentum, hpi, hphi, hn, hY⟩ := baseRates_continuous hr hy ha
  refine (hmetric.prodMk (hlapse.prodMk hshift)).prodMk ?_
  refine ((continuous_pi fun k => continuous_pi fun i => continuous_pi fun j => hgrad k i j).prodMk
    ((continuous_pi fun i => continuous_pi fun j => hmomentum i j).prodMk
    (hpi.prodMk ((continuous_pi hphi).prodMk ((continuous_pi hn).prodMk
    (continuous_pi fun i => continuous_pi (hY i))))))).prodMk ?_
  exact (continuous_pi (auxiliaryJet_continuous hv)).prodMk (continuous_pi (auxiliaryJet_continuous hw))

end QG.Scalar.Geometry
