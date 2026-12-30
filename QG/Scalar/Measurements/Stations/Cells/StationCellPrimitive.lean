import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-! Primitives with a fixed lower endpoint on the station cell. -/

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private abbrev PrimitiveCell := Icc (-(1/2:ℝ)) (1/2)
private abbrev PrimitiveProfile := C(PrimitiveCell, ℝ)

private theorem primitiveEndpoints_le : -(1/2:ℝ) ≤ 1/2 := by norm_num

private noncomputable def primitiveClip : ℝ → PrimitiveCell :=
  projIcc _ _ primitiveEndpoints_le

private theorem continuous_primitiveClip : Continuous primitiveClip := continuous_projIcc

/-- Integration from the left endpoint acts boundedly on continuous cell profiles. -/
private noncomputable def primitiveOperator : PrimitiveProfile →L[ℝ] PrimitiveProfile :=
  LinearMap.mkContinuous
    { toFun := fun F =>
        ⟨fun x => ∫ y in (-(1/2:ℝ))..(x : ℝ), F (primitiveClip y),
          (intervalIntegral.continuous_primitive
            (fun a b => (F.continuous.comp continuous_primitiveClip).intervalIntegrable a b)
            _).comp continuous_subtype_val⟩
      map_add' := fun F G => by
        ext x
        exact intervalIntegral.integral_add
          ((F.continuous.comp continuous_primitiveClip).intervalIntegrable _ _)
          ((G.continuous.comp continuous_primitiveClip).intervalIntegrable _ _)
      map_smul' := fun r F => by
        ext x
        exact intervalIntegral.integral_smul r (fun y => F (primitiveClip y)) }
    1 (fun F => by
      apply (ContinuousMap.norm_le _ (mul_nonneg zero_le_one (norm_nonneg F))).mpr
      intro x
      change ‖∫ y in (-(1/2:ℝ))..(x : ℝ), F (primitiveClip y)‖ ≤ 1 * ‖F‖
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (fun y _ => F.norm_coe_le_norm (primitiveClip y))).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr x.2.1), mul_comm 1]
      exact mul_le_mul_of_nonneg_left (by linarith [x.2.2]) (norm_nonneg F))

/-- The left-anchored primitive of analytic continuous profiles is analytic in the parameter. -/
theorem stationCellPrimitive {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set P} (f : P → ℝ → ℝ) (F : P → C(Icc (-(1/2:ℝ)) (1/2), ℝ))
    (ha : AnalyticOnNhd ℝ F U) (he : ∀ p ∈ U, ∀ x, F p x = f p x) :
    ∃ G : P → C(Icc (-(1/2:ℝ)) (1/2), ℝ), AnalyticOnNhd ℝ G U ∧
      ∀ p ∈ U, ∀ x, G p x = ∫ y in (-(1/2:ℝ))..(x : ℝ), f p y := by
  refine ⟨fun p => primitiveOperator (F p), fun p hp => ?_, fun p hp x => ?_⟩
  · exact (primitiveOperator.analyticAt (F p)).comp (ha p hp)
  · change (∫ y in (-(1/2:ℝ))..(x : ℝ), F p (primitiveClip y)) = _
    apply intervalIntegral.integral_congr
    intro y hy
    have hc : y ∈ PrimitiveCell :=
      uIcc_subset_Icc (left_mem_Icc.mpr primitiveEndpoints_le) x.2 hy
    change F p (primitiveClip y) = f p y
    rw [primitiveClip, projIcc_of_mem primitiveEndpoints_le hc]
    exact he p hp ⟨y, hc⟩

/-- The whole-line primitive is smooth at each point of the closed cell, including its endpoints. -/
theorem stationCellPrimitive_smooth {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (-(1/2:ℝ)) (1/2), ContDiffAt ℝ ∞ f x) :
    let g := fun x => ∫ y in (-(1/2:ℝ))..x, f y
    ∀ x ∈ Icc (-(1/2:ℝ)) (1/2), ContDiffAt ℝ ∞ g x ∧
      ∀ k : ℕ, iteratedDeriv (k+1) g x = iteratedDeriv k f x := by
  intro g x hx
  have hcCell : ContinuousOn f (Icc (-(1/2:ℝ)) (1/2)) :=
    fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hbase : IntervalIntegrable f volume (-(1/2:ℝ)) x :=
    (hcCell.mono (uIcc_subset_Icc (left_mem_Icc.mpr primitiveEndpoints_le) hx)).intervalIntegrable
  obtain ⟨s, hs, hc⟩ := contDiffAt_zero.mp (contDiffAt_infty.mp (hf x hx) 0)
  obtain ⟨l, u, hxl, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  have hcNear : ContinuousOn f (Ioo l u) := hc.mono hsub
  have hNear : Ioo l u ∈ 𝓝 x := isOpen_Ioo.mem_nhds hxl
  have hder (z : ℝ) (hz : z ∈ Ioo l u) : HasDerivAt g (f z) z := by
    have htail : IntervalIntegrable f volume x z :=
      (hcNear.mono (ordConnected_Ioo.uIcc_subset hxl hz)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right (hbase.trans htail)
      (hcNear.stronglyMeasurableAtFilter isOpen_Ioo z hz)
      (hcNear.continuousAt (isOpen_Ioo.mem_nhds hz))
  constructor
  · let L : ℝ ≃L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE
    have hsucc (n : ℕ) : ContDiffAt ℝ ((n : ℕ∞ω) + 1) g x := by
      refine contDiffAt_succ_iff_hasFDerivAt.mpr
        ⟨fun z => L (f z), ⟨Ioo l u, hNear, fun z hz => (hder z hz).hasFDerivAt⟩, ?_⟩
      exact L.contDiff.contDiffAt.comp x (contDiffAt_infty.mp (hf x hx) n)
    exact contDiffAt_infty.mpr fun n => (hsucc n).of_le (by simp)
  · have heq : deriv g =ᶠ[𝓝 x] f :=
      Filter.Eventually.mono hNear fun z hz => (hder z hz).deriv
    intro k
    rw [iteratedDeriv_succ']
    exact heq.iteratedDeriv_eq k

end QG.Scalar.Measurements.Stations
