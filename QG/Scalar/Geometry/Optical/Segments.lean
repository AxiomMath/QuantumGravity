import QG.Scalar.Geometry.Optical.Rays
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.ProjIcc

/-! A fixed compact parameter space for all the characteristic subsegments.

At a prescribed (u,v), each of the two coordinates of a subproblem
is a linear form of norm at most one on (u,v). This remains true on
every ray from the axis or the equator and upon interchanging u,v.
The parameter space is independent of (u,v), including at (0,0). -/

noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology

namespace QG.Scalar.Geometry.Optical

set_option autoImplicit false
set_option maxHeartbeats 700000

abbrev Form := closedBall (0 : Plane →L[ℝ] ℝ) 1

abbrev Segment := Form × Form

abbrev Profile := C(Segment, ℝ)

def point (p : Plane) (x : Segment) : Plane := (x.1.val p, x.2.val p)

theorem point_continuous : Continuous (Function.uncurry point) := by
  unfold Function.uncurry point
  fun_prop

def origin : Segment :=
  (⟨ContinuousLinearMap.fst ℝ ℝ ℝ,by
    rw [mem_closedBall_zero_iff]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun p => by simp [Prod.norm_def])⟩,
   ⟨ContinuousLinearMap.snd ℝ ℝ ℝ,by
    rw [mem_closedBall_zero_iff]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun p => by simp [Prod.norm_def])⟩)

theorem point_origin (p : Plane) : point p origin = p := rfl

theorem point_zero (x : Segment) : point 0 x = 0 := by simp [point]

theorem square_iff {ε : ℝ} {p : Plane} : p ∈ square ε ↔ ‖p‖ < ε := by
  simp only [square,mem_prod,mem_Ioo,Prod.norm_def,max_lt_iff,Real.norm_eq_abs,abs_lt]

theorem point_mem {p : Plane} {ε : ℝ} (hp : p ∈ square ε) (x : Segment) :
    point p x ∈ square ε := by
  have h (w : Form) : ‖w.val p‖ < ε :=
    (w.val.le_of_opNorm_le (mem_closedBall_zero_iff.mp w.property) p).trans_lt
      (by simpa using square_iff.mp hp)
  rw [square_iff,Prod.norm_def]
  exact max_lt (h x.1) (h x.2)

/-- Coordinate profiles, linear in the evaluation point. -/
def first : Plane →L[ℝ] Profile :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => ⟨fun x => x.1.val p, by fun_prop⟩
    map_add' := fun a b => ContinuousMap.ext fun x => x.1.val.map_add a b
    map_smul' := fun c a => ContinuousMap.ext fun x => x.1.val.map_smul c a }

def second : Plane →L[ℝ] Profile :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => ⟨fun x => x.2.val p, by fun_prop⟩
    map_add' := fun a b => ContinuousMap.ext fun x => x.2.val.map_add a b
    map_smul' := fun c a => ContinuousMap.ext fun x => x.2.val.map_smul c a }

theorem first_apply (p : Plane) (x : Segment) : first p x = (point p x).1 := rfl

theorem second_apply (p : Plane) (x : Segment) : second p x = (point p x).2 := rfl

private def blend (a b : Form) (t : ℝ) : Form :=
  let s := projIcc 0 1 zero_le_one t
  ⟨(1-s.val) • a.val + s.val • b.val,
    convex_closedBall _ _ a.property b.property (sub_nonneg.mpr s.property.2)
      s.property.1 (sub_add_cancel 1 _)⟩

private def reflect (w : Form) : Form :=
  ⟨-w.val, by simpa only [mem_closedBall_zero_iff,norm_neg] using w.property⟩

private theorem blend_eval (a b : Form) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (p : Plane) :
    (blend a b t).val p = mix (a.val p) (b.val p) t := by
  simp only [blend,projIcc_of_mem _ ht,add_apply,smul_apply,smul_eq_mul,mix]
  ring

def axisSegment (x : Segment) (t : ℝ) : Segment := (x.1,blend x.1 x.2 t)

def initialSegment (x : Segment) (t : ℝ) : Segment := (blend (reflect x.2) x.1 t,x.2)

theorem axisSegment_continuous : Continuous (Function.uncurry axisSegment) := by
  have hc : Continuous (fun p : Segment × ℝ => (projIcc 0 1 zero_le_one p.2).val) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)
  unfold Function.uncurry axisSegment blend
  refine (continuous_fst.fst).prodMk (Continuous.subtype_mk ?_ _)
  exact ((continuous_const.sub hc).smul continuous_fst.fst.subtype_val).add
    (hc.smul continuous_fst.snd.subtype_val)

theorem initialSegment_continuous : Continuous (Function.uncurry initialSegment) := by
  have hc : Continuous (fun p : Segment × ℝ => (projIcc 0 1 zero_le_one p.2).val) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)
  unfold Function.uncurry initialSegment blend reflect
  refine (Continuous.subtype_mk ?_ _).prodMk continuous_fst.snd
  exact ((continuous_const.sub hc).smul continuous_fst.snd.subtype_val.neg).add
    (hc.smul continuous_fst.fst.subtype_val)

theorem point_axis (p : Plane) (x : Segment) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    point p (axisSegment x t) = axisRay (point p x) t :=
  Prod.ext rfl (blend_eval _ _ ht p)

theorem point_initial (p : Plane) (x : Segment) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    point p (initialSegment x t) = initialRay (point p x) t :=
  Prod.ext (blend_eval _ _ ht p) rfl

theorem point_swap (p : Plane) (x : Segment) : point p x.swap = (point p x).swap := rfl

private def segmentMean (s : Segment → ℝ → Segment) (hs : Continuous (Function.uncurry s))
    (i : ℕ) : Profile →L[ℝ] Profile :=
  let g (f : Profile) (x : Segment) (t : ℝ) := t^i * f (s x t)
  have hc (f : Profile) : Continuous (Function.uncurry (g f)) :=
    (continuous_snd.pow i).mul (f.continuous.comp hs)
  let op : Profile →ₗ[ℝ] Profile :=
    { toFun := fun f =>
        ⟨fun x => ∫ t in (0:ℝ)..1, g f x t,
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hc f) 0 1⟩
      map_add' := fun f k => by
        ext x
        change (∫ t in (0:ℝ)..1, g (f+k) x t) =
          (∫ t in (0:ℝ)..1, g f x t) + ∫ t in (0:ℝ)..1, g k x t
        rw [← intervalIntegral.integral_add (((hc f).uncurry_left x).intervalIntegrable _ _)
          (((hc k).uncurry_left x).intervalIntegrable _ _)]
        simp [g,mul_add]
      map_smul' := fun r f => by
        ext x
        change (∫ t in (0:ℝ)..1, g (r • f) x t) = r * ∫ t in (0:ℝ)..1, g f x t
        rw [← intervalIntegral.integral_const_mul]
        simp [g,mul_left_comm] }
  let result := LinearMap.mkContinuous (σ := RingHom.id ℝ) (E := Profile) (F := Profile) op 1 (fun f => by
      apply (ContinuousMap.norm_le (op f) (mul_nonneg zero_le_one (norm_nonneg f))).mpr
      intro x
      change ‖∫ t in (0:ℝ)..1, g f x t‖ ≤ 1 * ‖f‖
      suffices h : ∀ t ∈ uIoc (0:ℝ) 1, ‖g f x t‖ ≤ ‖f‖ by
        simpa using intervalIntegral.norm_integral_le_of_norm_le_const h
      intro t ht
      have h : t ∈ Icc (0:ℝ) 1 := by simpa using uIoc_subset_uIcc ht
      have ht' : ‖t‖ ≤ 1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
      rw [show g f x t = t^i * f (s x t) from rfl,norm_mul,norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht')).trans
        (f.norm_coe_le_norm _))
  result

def alongAxis (i : ℕ) := segmentMean axisSegment axisSegment_continuous i

def fromInitial := segmentMean initialSegment initialSegment_continuous 0

def exchange : Profile →L[ℝ] Profile := ContinuousMap.compCLM ℝ ℝ ⟨Prod.swap,continuous_swap⟩

theorem alongAxis_apply (i : ℕ) (f : Profile) (x : Segment) :
    alongAxis i f x = ∫ t in (0:ℝ)..1, t^i * f (axisSegment x t) := rfl

theorem fromInitial_apply (f : Profile) (x : Segment) :
    fromInitial f x = ∫ t in (0:ℝ)..1, f (initialSegment x t) := by
  change (∫ t in (0:ℝ)..1, t^0 * f (initialSegment x t)) = _
  simp only [pow_zero,one_mul]

theorem exchange_apply (f : Profile) (x : Segment) : exchange f x = f x.swap := rfl

theorem alongAxis_one : alongAxis 0 1 = 1 := by
  ext x
  simp [alongAxis_apply]

end QG.Scalar.Geometry.Optical
