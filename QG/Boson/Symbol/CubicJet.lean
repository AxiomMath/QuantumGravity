import QG.Boson.Symbol.Curvature
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
open Filter
open scoped Topology InnerProductSpace Matrix.Norms.Elementwise
namespace QG.Boson
open ScalarModel

/-- Metric perturbation, first and second spatial derivatives, and momentum matrix. -/
abbrev CubicJet := MetricMatrix × (MetricFirst × (MetricSecond × MetricMatrix))

def cubicJetFun (z : CubicJet) : ℂ :=
  (z.1 * z.2.2.2 * z.2.2.2).trace - 2 * curvatureJet (1 + z.1) z.2.1 z.2.2.1

private theorem analytic_eval {D E ι : Type*} [Fintype ι]
    [NormedAddCommGroup D] [NormedAddCommGroup E] [NormedSpace ℂ D] [NormedSpace ℂ E]
    {f : D → ι → E} {x : D} (hf : AnalyticAt ℂ f x) (i : ι) :
    AnalyticAt ℂ (fun y => f y i) x := by
  let L : (ι → E) →L[ℂ] E := ContinuousLinearMap.proj i
  exact (L.analyticAt (f x)).comp hf

theorem analytic_cubicJetFun : AnalyticAt ℂ cubicJetFun (0 : CubicJet) := by
  have h0 : AnalyticAt ℂ (fun z : CubicJet => z.1) 0 := analyticAt_fst
  have hrest : AnalyticAt ℂ (fun z : CubicJet => z.2) 0 := analyticAt_snd
  have h1 : AnalyticAt ℂ (fun z : CubicJet => z.2.1) 0 := analyticAt_fst.comp hrest
  have hrest' : AnalyticAt ℂ (fun z : CubicJet => z.2.2) 0 := analyticAt_snd.comp hrest
  have h2 : AnalyticAt ℂ (fun z : CubicJet => z.2.2.1) 0 := analyticAt_fst.comp hrest'
  have hp : AnalyticAt ℂ (fun z : CubicJet => z.2.2.2) 0 := analyticAt_snd.comp hrest'
  have hh0 (i j : Axis) : AnalyticAt ℂ (fun z : CubicJet => z.1 i j) 0 :=
    analytic_eval (analytic_eval h0 i) j
  have hhp (i j : Axis) : AnalyticAt ℂ (fun z : CubicJet => z.2.2.2 i j) 0 :=
    analytic_eval (analytic_eval hp i) j
  have hA (i j : Axis) : AnalyticAt ℂ (fun z : CubicJet => (1 + z.1) i j) 0 := by
    simp only [Matrix.add_apply]
    exact analyticAt_const.add (hh0 i j)
  have hR := analytic_curvatureJet hA
    (fun d i j => analytic_eval (analytic_eval (analytic_eval h1 d) i) j)
    (fun e d i j => analytic_eval (analytic_eval (analytic_eval (analytic_eval h2 e) d) i) j)
    (by simp)
  have hT : AnalyticAt ℂ (fun z : CubicJet => (z.1 * z.2.2.2 * z.2.2.2).trace) 0 := by
    simp only [Matrix.trace, Matrix.diag]
    exact Finset.analyticAt_fun_sum _ fun i _ => analytic_matrix_mul (analytic_matrix_mul hh0 hhp) hhp i i
  exact hT.sub (analyticAt_const.mul hR)

def cubicJetDifferential : ContinuousMultilinearMap ℂ (fun _ : Fin 3 => CubicJet) ℂ :=
  iteratedFDeriv ℂ 3 cubicJetFun 0

private def realLine (z : CubicJet) : ℝ →L[ℝ] CubicJet :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight z

private theorem cubicJet_line_derivative (z : CubicJet) :
    iteratedDeriv 3 (fun t : ℝ => cubicJetFun ((t : ℂ) • z)) 0 =
      cubicJetDifferential (fun _ => z) := by
  rcases analytic_cubicJetFun with ⟨p, hp⟩
  have hp₀ : HasFPowerSeriesAt cubicJetFun (p.restrictScalars ℝ) (realLine z 0) := by
    simpa only [realLine, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      zero_smul] using hp.restrictScalars (𝕜 := ℝ)
  obtain ⟨r, hr⟩ := hp₀.compContinuousLinearMap (u := realLine z)
  obtain ⟨s, hs⟩ := hp
  change iteratedDeriv 3 (cubicJetFun ∘ realLine z) 0 = cubicJetDifferential (fun _ => z)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  calc
    _ = ∑ σ : Equiv.Perm (Fin 3),
        ((p.restrictScalars ℝ).compContinuousLinearMap (realLine z)) 3 (fun _ => 1) :=
      hr.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin 3 => 1)
    _ = ∑ σ : Equiv.Perm (Fin 3), p 3 (fun _ => z) := by
      apply Finset.sum_congr rfl
      intro σ _
      change p 3 (fun _ => realLine z 1) = p 3 (fun _ => z)
      rw [show realLine z 1 = z by simp [realLine]]
    _ = _ := (hs.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin 3 => z)).symm

def normalizedCubicJet (r : ℂ) (q p : CMetric) : CubicJet :=
  (q 0, r⁻¹ • (fun d => cdMatrix q d 0),
    (r ^ 2)⁻¹ • (fun e d => Matrix.of fun i j => cd (fun y => cd (fun z => q z i j) d y) e 0),
    r⁻¹ • p 0)

private theorem affine_derivative {q : CMetric}
    (hq : ∀ x i j, AnalyticAt ℝ (fun y => q y i j) x)
    (t : ℂ) (d i j : Axis) :
    (fun x => cd (fun y => (1 + t • q y) i j) d x) =
      fun x => t * cd (fun y => q y i j) d x := by
  funext x
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [cd_add (f := fun _ => (1 : MetricMatrix) i j) (g := fun y => t * q y i j)
    (differentiableAt_const _) (analyticAt_const.mul (hq x i j)).differentiableAt,
    cd_const, zero_add, cd_const_mul (f := fun y => q y i j) t (hq x i j).differentiableAt]

private theorem affine_curvature_germ {q p : CMetric} {r : ℂ} (hr : r ≠ 0)
    (hq : ∀ x i j, AnalyticAt ℝ (fun y => q y i j) x)
    (hq' : ∀ d i j, AnalyticAt ℝ (fun y => cd (fun z => q z i j) d y) 0) :
    (fun t : ℝ => curvatureDensity (fun x => 1 + (t : ℂ) • q x) 0) =ᶠ[𝓝 0]
      (fun t : ℝ => r ^ 2 * curvatureJet (1 + ((t : ℂ) • normalizedCubicJet r q p).1)
        ((t : ℂ) • normalizedCubicJet r q p).2.1 ((t : ℂ) • normalizedCubicJet r q p).2.2.1) := by
  have ht (i j : Axis) : AnalyticAt ℝ (fun t : ℝ => (1 + (t : ℂ) • q 0) i j) 0 := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact analyticAt_const.add ((Complex.ofRealCLM.analyticAt _).mul analyticAt_const)
  have hdet0 : (1 + ((0 : ℝ) : ℂ) • q 0).det ≠ 0 := by simp
  have hdet := (analytic_matrix_det ht).continuousAt.eventually_ne hdet0
  filter_upwards [hdet] with t htd
  let h : CMetric := fun x => 1 + (t : ℂ) • q x
  have hh (i j : Axis) : AnalyticAt ℝ (fun y => h y i j) 0 := by
    simp only [h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact analyticAt_const.add (analyticAt_const.mul (hq 0 i j))
  have heq (d i j : Axis) : (fun x => cd (fun y => h y i j) d x) =
      fun x => (t : ℂ) * cd (fun y => q y i j) d x := affine_derivative hq t d i j
  have hh' (d i j : Axis) : AnalyticAt ℝ (fun y => cd (fun z => h z i j) d y) 0 := by
    rw [heq]
    exact analyticAt_const.mul (hq' d i j)
  change curvatureDensity h 0 = _
  rw [curvatureDensity_eq_jet hh hh' htd, ← curvatureJet_scale]
  congr 1
  · funext d
    ext i j
    simp only [cdMatrix, Matrix.of_apply, Prod.smul_snd, Prod.smul_fst, normalizedCubicJet,
      Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [congrFun (heq d i j) 0]
    field_simp [hr]
  · funext e d
    ext i j
    simp only [Matrix.of_apply, Prod.smul_fst, Prod.smul_snd, normalizedCubicJet,
      Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [heq d i j, cd_const_mul (f := fun y => cd (fun z => q z i j) d y) _
      (hq' d i j).differentiableAt]
    field_simp [hr]

private theorem trace_normalized {q p : CMetric} {r : ℂ} (hr : r ≠ 0) :
    r ^ 2 * ((normalizedCubicJet r q p).1 * (normalizedCubicJet r q p).2.2.2 *
      (normalizedCubicJet r q p).2.2.2).trace = (q 0 * p 0 * p 0).trace := by
  simp only [normalizedCubicJet, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  field_simp [hr]

theorem tensorCubic_jet {q p : CMetric} {r : ℂ} (hr : r ≠ 0)
    (hq : ∀ x i j, AnalyticAt ℝ (fun y => q y i j) x)
    (hq' : ∀ d i j, AnalyticAt ℝ (fun y => cd (fun z => q z i j) d y) 0) :
    tensorCubic q p = r ^ 2 *
      cubicJetDifferential (fun _ => normalizedCubicJet r q p) / 6 := by
  let z := normalizedCubicJet r q p
  let T := (z.1 * z.2.2.2 * z.2.2.2).trace
  let R (t : ℝ) := curvatureJet (1 + ((t : ℂ) • z).1)
    ((t : ℂ) • z).2.1 ((t : ℂ) • z).2.2.1
  have hA (i j : Axis) : AnalyticAt ℂ (fun t : ℂ => (1 + t • z.1) i j) 0 := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hR_c : AnalyticAt ℂ (fun t : ℂ => curvatureJet (1 + t • z.1)
      (t • z.2.1) (t • z.2.2.1)) 0 := by
    refine analytic_curvatureJet hA (fun d i j => ?_) (fun e d i j => ?_) (by simp)
    · simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
      exact analyticAt_id.mul analyticAt_const
    · simp only [Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
      exact analyticAt_id.mul analyticAt_const
  have hR_r : AnalyticAt ℝ R 0 := by
    have h : AnalyticAt ℝ (fun t : ℂ => curvatureJet (1 + t • z.1)
        (t • z.2.1) (t • z.2.2.1)) (Complex.ofRealCLM 0) := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_zero] using
        hR_c.restrictScalars (𝕜 := ℝ)
    exact h.comp (Complex.ofRealCLM.analyticAt (0 : ℝ))
  have hR_diff : ContDiffAt ℝ 3 R 0 := hR_r.contDiffAt
  have hline : (fun t : ℝ => cubicJetFun ((t : ℂ) • z)) =
      fun t : ℝ => (t ^ 3 : ℝ) • T - 2 * R t := by
    funext t
    simp only [cubicJetFun, Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_pow, T, R]
    ring
  have hT_diff : ContDiffAt ℝ 3 (fun t : ℝ => (t ^ 3 : ℝ) • T) 0 :=
    ((contDiff_id.pow 3).contDiffAt.smul contDiffAt_const)
  have hdT : iteratedDeriv 3 (fun t : ℝ => (t ^ 3 : ℝ) • T) 0 = 6 * T := by
    rw [iteratedDeriv_smul_const (f := fun t : ℝ => t ^ 3) (contDiff_id.pow 3).contDiffAt,
      iteratedDeriv_fun_pow_zero]
    norm_num [Complex.real_smul]
  have hD := cubicJet_line_derivative z
  rw [hline, iteratedDeriv_fun_sub hT_diff (contDiffAt_const.mul hR_diff), hdT,
    iteratedDeriv_const_mul_field] at hD
  have hEq : (fun t : ℝ => curvatureDensity (fun x => 1 + (t : ℂ) • q x) 0) =ᶠ[𝓝 0]
      fun t : ℝ => r ^ 2 * R t := affine_curvature_germ hr hq hq'
  unfold tensorCubic
  rw [hEq.iteratedDeriv_eq 3, iteratedDeriv_const_mul_field, ← trace_normalized (q := q) (p := p) hr]
  change r ^ 2 * T - 2 * (r ^ 2 * iteratedDeriv 3 R 0) / 6 =
    r ^ 2 * cubicJetDifferential (fun _ => z) / 6
  rw [← hD]
  ring

end QG.Boson
