import QG.Scalar.Geometry.Optical.Implicit
import QG.Scalar.Measurements.Stations.Cells.StationCellCore
import QG.Scalar.Measurements.Stations.Cells.StationCellLift
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Order.ProjIcc

/-! Analytic inversion of the incoming affine clock through zero radius. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology unitInterval

namespace QG.Scalar.Geometry.Optical

open QG.Scalar.Measurements.Stations (StationCellAxis stationCellLift stationCellSpatial)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private def rayProfile : StationCellAxis →L[ℝ] C(unitInterval, StationCellAxis × ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w => ⟨fun t => ((w.1,w.2 * t),w.1.2.1 - w.2 * t), by fun_prop⟩
    map_add' := fun w v => by
      apply ContinuousMap.ext
      intro t
      change (((w.1 + v.1),(w.2 + v.2) * (t:ℝ)),
        w.1.2.1 + v.1.2.1 - (w.2 + v.2) * (t:ℝ)) =
        ((w.1,w.2 * (t:ℝ)),w.1.2.1 - w.2 * (t:ℝ)) +
        ((v.1,v.2 * (t:ℝ)),v.1.2.1 - v.2 * (t:ℝ))
      simp only [Prod.mk_add_mk,add_mul]
      exact Prod.ext rfl (by ring)
    map_smul' := fun c w => by
      apply ContinuousMap.ext
      intro t
      change (((c • w.1),(c * w.2) * (t:ℝ)),c * w.1.2.1 - (c * w.2) * (t:ℝ)) =
        c • ((w.1,w.2 * (t:ℝ)),w.1.2.1 - w.2 * (t:ℝ))
      simp only [Prod.smul_mk,smul_eq_mul,mul_assoc,mul_sub] }

private def unitClip : ℝ → unitInterval := projIcc 0 1 zero_le_one

/-- Integration over the fixed unit interval is bounded in the supremum norm. -/
private def rayIntegral : C(unitInterval, ℝ) →L[ℝ] ℝ :=
  have hc (f : C(unitInterval, ℝ)) : IntervalIntegrable (fun t => f (unitClip t)) volume 0 1 :=
    (f.continuous.comp continuous_projIcc).intervalIntegrable _ _
  LinearMap.mkContinuous {
    toFun := fun f => ∫ t in (0:ℝ)..1, f (unitClip t)
    map_add' := fun f g => intervalIntegral.integral_add (hc f) (hc g)
    map_smul' := fun c f => intervalIntegral.integral_smul c (fun t => f (unitClip t)) }
    1 (fun f => by
      change ‖∫ t in (0:ℝ)..1, f (unitClip t)‖ ≤ 1 * ‖f‖
      simpa only [sub_zero,abs_one,one_mul,mul_one] using
        (intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0:ℝ)) (b := 1) (fun t _ => f.norm_coe_le_norm (unitClip t))))

private def rayMean (E : StationCellAxis × ℝ → ℝ) (w : StationCellAxis) : ℝ :=
  ∫ t in (0:ℝ)..1, E ((w.1,w.2 * t),w.1.2.1 - w.2 * t)

private theorem rayMean_analytic {E : StationCellAxis × ℝ → ℝ} (hE : AnalyticAt ℝ E 0) :
    AnalyticAt ℝ (rayMean E) 0 := by
  obtain ⟨A,hA,hEval⟩ := stationCellLift (X := unitInterval) hE
  have hProfile : AnalyticAt ℝ (fun w : StationCellAxis => A (rayProfile w)) 0 :=
    hA.fun_comp_of_eq (rayProfile.analyticAt _) (map_zero _)
  have ht : Tendsto rayProfile (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using rayProfile.continuous.continuousAt (x := 0).tendsto
  apply ((rayIntegral.analyticAt _).comp hProfile).congr
  filter_upwards [ht.eventually hEval] with w hw
  change (∫ t in (0:ℝ)..1, A (rayProfile w) (unitClip t)) = rayMean E w
  apply intervalIntegral.integral_congr
  intro t ht
  change A (rayProfile w) (unitClip t) = E ((w.1,w.2 * t),w.1.2.1 - w.2 * t)
  rw [hw,zero_add]
  have ht' : t ∈ Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  rw [unitClip,projIcc_of_mem zero_le_one ht']
  rfl

/-- The incoming affine clock has an analytic inverse near the normalized affine coordinate
`5/6`, with positive spatial derivative for positive radius. -/
theorem scaled_inverse {E : StationCellAxis × ℝ → ℝ} (hE : AnalyticAt ℝ E 0) (h₀ : E 0 = 1) :
    ∃ X : StationCellAxis → ℝ, ∀ᶠ z in 𝓝 ((0 : ℝ × ℝ × ℝ),(5:ℝ)/6),
      AnalyticAt ℝ X z ∧ (0 < z.1.2.1 → X z ∈ Ioo 0 z.1.2.1 ∧
        0 < deriv (fun y => X (z.1,y)) z.2 ∧
        z.1.2.1 * z.2 * Real.sqrt (E ((z.1,0),z.1.2.1)) =
          ∫ y in (0:ℝ)..X z, E ((z.1,y),z.1.2.1-y)) := by
  let a : ℝ := 5/6
  let z₀ : StationCellAxis := (0,a)
  let w₀ : StationCellAxis × ℝ := (z₀,a)
  let b (z : StationCellAxis) := z.1.2.1
  let axis (z : StationCellAxis) : StationCellAxis × ℝ := ((z.1,0),b z)
  let sample (w : StationCellAxis × ℝ) : StationCellAxis := (w.1.1,b w.1 * w.2)
  let axisFactor (z : StationCellAxis) := Real.sqrt (E (axis z))
  let op (w : StationCellAxis × ℝ) := w.2 + w.1.2 * axisFactor w.1 - w.2 * rayMean E (sample w)
  have hb {z : StationCellAxis} : AnalyticAt ℝ b z :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)
  have hAxis : AnalyticAt ℝ axis z₀ := (analyticAt_fst.prod analyticAt_const).prod hb
  have hAxisE : AnalyticAt ℝ (fun z => E (axis z)) z₀ := hE.fun_comp_of_eq hAxis rfl
  have hAxisPos : 0 < E (axis z₀) := by
    change 0 < E 0
    rw [h₀]
    exact zero_lt_one
  have hAxisFactor : AnalyticAt ℝ axisFactor z₀ := by
    have hLog := (analyticAt_log hAxisPos).fun_comp
      (f := fun z : StationCellAxis => E (axis z)) hAxisE
    have hExp : AnalyticAt ℝ (fun z => Real.exp (Real.log (E (axis z)) * (1/2))) z₀ :=
      analyticAt_rexp.comp (hLog.mul analyticAt_const)
    apply hExp.congr
    filter_upwards [hAxisE.continuousAt.eventually (isOpen_Ioi.mem_nhds hAxisPos)] with z hz
    exact ((Real.sqrt_eq_rpow _).trans (Real.rpow_def_of_pos hz _)).symm
  have hSample : AnalyticAt ℝ sample w₀ := (analyticAt_fst.comp analyticAt_fst).prod
    ((hb.fun_comp analyticAt_fst).fun_mul analyticAt_snd)
  have hSample₀ : sample w₀ = 0 := by simp [sample,w₀,z₀,b]
  have hMean := (rayMean_analytic hE).fun_comp_of_eq hSample hSample₀
  have hFst : AnalyticAt ℝ (Prod.fst : StationCellAxis × ℝ → StationCellAxis) w₀ := analyticAt_fst
  have hOp : AnalyticAt ℝ op w₀ :=
    (analyticAt_snd.fun_add ((analyticAt_snd.comp analyticAt_fst).fun_mul
      (hAxisFactor.fun_comp_of_eq hFst rfl))).fun_sub (analyticAt_snd.fun_mul hMean)
  have hFlat (y l : ℝ) : op ((0,y),l) = y := by
    simp [op,axisFactor,axis,sample,b,rayMean,Prod.mk_zero_zero,h₀,intervalIntegral.integral_const]
  obtain ⟨g,hg₀,hg,hBranch⟩ := analytic_fixed hOp (hFlat a)
  let d (z : StationCellAxis) := deriv (fun y => g (z.1,y)) z.2
  let X (z : StationCellAxis) := b z * g z
  have hD : AnalyticAt ℝ d z₀ := by
    simpa only [d,iteratedDeriv_one] using stationCellSpatial hg 1
  have hLine : (fun y : ℝ => g (0,y)) =ᶠ[𝓝 a] id := by
    have ht : Tendsto (fun y : ℝ => ((0 : ℝ × ℝ × ℝ),y)) (𝓝 a) (𝓝 z₀) :=
      (continuousAt_const.prodMk continuousAt_id).tendsto
    filter_upwards [ht.eventually hBranch] with y hy
    change g (0,y) = y
    exact hy.fixed.trans (hFlat y (g (0,y)))
  have hd₀ : d z₀ = 1 := hLine.deriv_eq.trans (hasDerivAt_id' a).deriv
  have hdPos : ∀ᶠ z in 𝓝 z₀, 0 < d z :=
    hD.continuousAt.eventually (isOpen_Ioi.mem_nhds (show 0 < d z₀ by rw [hd₀]; norm_num))
  have hgRange : ∀ᶠ z in 𝓝 z₀, g z ∈ Ioo (0:ℝ) 1 :=
    hg.continuousAt.eventually (isOpen_Ioo.mem_nhds (show g z₀ ∈ Ioo (0:ℝ) 1 by
      rw [hg₀]
      norm_num [a]))
  refine ⟨X,?_⟩
  filter_upwards [hBranch,hdPos,hgRange] with z hz hdz hgz
  refine ⟨hb.fun_mul hz.analytic,fun hbPos => ⟨⟨mul_pos hbPos hgz.1,?_⟩,?_,?_⟩⟩
  · exact mul_lt_of_lt_one_right hbPos hgz.2
  · have hLineAt : AnalyticAt ℝ (fun y : ℝ => g (z.1,y)) z.2 :=
      hz.analytic.fun_comp (analyticAt_const.prod analyticAt_id)
    have hXD : HasDerivAt (fun y : ℝ => X (z.1,y)) (b z * d z) z.2 :=
      hLineAt.differentiableAt.hasDerivAt.const_mul (b z)
    rw [hXD.deriv]
    exact mul_pos hbPos hdz
  · have hFix := hz.fixed
    change g z = g z + z.2 * axisFactor z - g z * rayMean E (z.1,X z) at hFix
    have hNorm : z.2 * axisFactor z = g z * rayMean E (z.1,X z) := by linarith only [hFix]
    calc
      z.1.2.1 * z.2 * Real.sqrt (E ((z.1,0),z.1.2.1)) = X z * rayMean E (z.1,X z) := by
        change b z * z.2 * axisFactor z = b z * g z * rayMean E (z.1,X z)
        rw [mul_assoc,hNorm,← mul_assoc]
      _ = _ := by
        simpa only [rayMean,mul_zero,mul_one,smul_eq_mul] using
          intervalIntegral.smul_integral_comp_mul_left
            (fun y : ℝ => E ((z.1,y),b z-y)) (X z) (a := 0) (b := 1)

end QG.Scalar.Geometry.Optical
