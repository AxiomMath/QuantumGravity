import QG.Geometry.Constraints.EinsteinChart
import QG.Geometry.Constraints.OneForm
import QG.Approximation.Symbols.Flat

/-! The minus exterior derivative of the pulled-back canonical one-form on two constant
Schwartz variations is precisely the form σ. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024
variable {c : Constants} {C : Chart c} {z : Label}

theorem smallData_open (r : ℝ) : IsOpen {v : Label | smallData r v} :=
  isOpen_lt (((continuous_sliceNorm 8 (-3/4)).comp continuous_fst).add
    ((continuous_sliceNorm 7 (-7/4)).comp continuous_snd)) continuous_const

theorem ChartBounds.u_variation (H : ChartBounds C) (hz : smallData C.radius z)
    (v : Label) (x : Space3) :
    AnalyticAt ℝ (fun t : ℝ => (C.solve (z + t • v)).u x) 0 := by
  let L := includeLabel 5
  let F := fun t : ℝ => L z + t • L v
  let P : Unknown 5 →L[ℝ] ℝ := sobEval 7 0 x ∘L ContinuousLinearMap.fst ℝ _ _
  have hF : AnalyticAt ℝ F 0 := analyticAt_const.fun_add (analyticAt_id.fun_smul analyticAt_const)
  have ha : AnalyticAt ℝ (einsteinGerm c 5).solve (F 0) := by
    rw [show F 0 = L z by simp [F]]
    exact (H.analytic _ (smallData_include hz)).1
  rw [H.solution]
  simp only [einsteinSolve, SolutionGerm.atLabel, map_add, map_smul]
  exact (P.analyticAt _).comp (ha.comp hF)

theorem ChartBounds.metric_variation (H : ChartBounds C) (hz : smallData C.radius z)
    (v : Label) (x : Space3) (i j : Axis) :
    HasDerivAt (fun t : ℝ => metric c (z + t • v) (C.solve (z + t • v)) x i j)
      (deriv (fun t : ℝ => (C.solve (z + t • v)).u x) 0 * kr i j +
        c.kappa * v.1.1.val i j x) 0 := by
  have hu := (H.u_variation hz v x).differentiableAt.hasDerivAt
  have hq : HasDerivAt (fun t : ℝ => z.1.1.val i j x + t * v.1.1.val i j x)
      (v.1.1.val i j x) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (v.1.1.val i j x)).const_add (z.1.1.val i j x))
  exact ((hu.const_add 1).mul_const _).add (hq.const_mul _)

def chartFormDensity (C : Chart c) (z v : Label) (x : Space3) :=
  z.2.2 x * v.1.2 x + ∑ i, ∑ j, piTensor c z (C.solve z) x i j *
    deriv (fun t : ℝ => metric c (z + t • v) (C.solve (z + t • v)) x i j) 0

def chartForm (C : Chart c) (z v : Label) := ∫ x, chartFormDensity C z v x

theorem ChartBounds.canonical (H : ChartBounds C) (hz : smallData C.radius z) (v : Label) :
    Integrable (chartFormDensity C z v) ∧ chartForm C z v = flat z.2 v.1 := by
  obtain ⟨hr, hn, _⟩ := C.branch z hz
  let du := fun x => deriv (fun t : ℝ => (C.solve (z + t • v)).u x) 0
  have he : chartFormDensity C z v = canonicalDensity c z (C.solve z) v.1 du := by
    funext x
    simp only [chartFormDensity, (H.metric_variation hz v x _ _).deriv, canonicalDensity, du]
  rw [chartForm, he]
  exact one_form c z hr (hn.trans ENNReal.ofReal_lt_top) v.1 du

theorem ChartBounds.form_variation (H : ChartBounds C) (hz : smallData C.radius z)
    (v w : Label) :
    HasDerivAt (fun t : ℝ => chartForm C (z + t • w) v) (flat w.2 v.1) 0 := by
  have ht : Tendsto (fun t : ℝ => z + t • w) (𝓝 0) (𝓝 z) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp)
  have h : HasDerivAt (fun t : ℝ => flat z.2 v.1 + t * flat w.2 v.1) (flat w.2 v.1) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (flat w.2 v.1)).const_add (flat z.2 v.1))
  apply h.congr_of_eventuallyEq
  filter_upwards [ht.eventually ((smallData_open _).eventually_mem hz)] with t hsmall
  rw [(H.canonical hsmall v).2]
  simp only [Prod.snd_add, Prod.smul_snd, Approximation.flat_eq_inner, map_add, map_smul,
    inner_add_left, real_inner_smul_left]

theorem chart_symplectic (H : ChartBounds C) (hz : smallData C.radius z) (v w : Label) :
    deriv (fun t : ℝ => chartForm C (z + t • w) v) 0 -
      deriv (fun t : ℝ => chartForm C (z + t • v) w) 0 = ScalarModel.sigma v w := by
  rw [(H.form_variation hz v w).deriv, (H.form_variation hz w v).deriv, ScalarModel.sigma,
    Approximation.flat_eq_inner, Approximation.flat_eq_inner v.1 w.2, real_inner_comm]

end QG.Geometry
