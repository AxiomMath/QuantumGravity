import QG.Scalar.Geometry.Optical.Iteration

/-! Exact evaluation of the analytic iteration on smooth physical solutions. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.Optical

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {p : Plane} {γ ε : ℝ} {s : State} {f : Fields}

def Initial.agrees (d : Initial) (a : Plane) (f : Fields) (ε : ℝ) : Prop :=
  ∀ v ∈ Ioo (-ε) ε, f.B (-v,v) = d.B (a,v) ∧ f.h (-v,v) = d.h (a,v)

structure Samples (s : State) (f : Fields) (p : Plane) : Prop where
  B : ∀ x, s.1 x = f.B (point p x)
  jet : ∀ x, s.2.1 x = f.h (point p x)
  rate : ∀ x, s.2.2 x = f.L (point p x)

private theorem profile_of {g : Plane → ℝ} (hg : ∀ p ∈ square ε, ContinuousAt g p) :
    ∃ w : square ε → Profile, Continuous w ∧ ∀ p x, w p x = g (point p.val x) := by
  have hc : Continuous (fun z : square ε × Segment => g (point z.1.val z.2)) := by
    refine continuous_iff_continuousAt.mpr (fun z => ?_)
    exact (hg _ (point_mem z.1.property z.2)).comp (f := fun q : square ε × Segment => point q.1.val q.2)
      (point_continuous.comp (continuous_fst.subtype_val.prodMk continuous_snd)).continuousAt
  let w (p : square ε) : Profile := ⟨fun x => g (point p.val x),hc.comp (continuous_const.prodMk continuous_id)⟩
  exact ⟨w,ContinuousMap.continuous_of_continuous_uncurry w hc,fun _ _ => rfl⟩

theorem Fields.Solution.profiles (h : f.Solution γ ε) :
    ∃ w : square ε → State, Continuous w ∧ ∀ p, Samples (w p) f p.val := by
  obtain ⟨B,hB,hB'⟩ := profile_of (fun p hp => (h.regular p hp).B.continuousAt)
  obtain ⟨j,hj,hj'⟩ := profile_of (fun p hp => (h.regular p hp).jet.continuousAt)
  obtain ⟨l,hl,hl'⟩ := profile_of (fun p hp => (h.regular p hp).L.continuousAt)
  exact ⟨fun p => (B p,j p,l p),hB.prodMk (hj.prodMk hl),fun p => ⟨hB' p,hj' p,hl' p⟩⟩

private theorem axis_eval (i : ℕ) {u : Profile} {g : Plane → ℝ}
    (hu : ∀ x, u x = g (point p x)) (x : Segment) :
    alongAxis i u x = radialMean g i (point p x) := by
  rw [alongAxis_apply,radialMean]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [hu,point_axis _ _ (by simpa using ht)]

private theorem initial_eval {u : Profile} {g : Plane → ℝ}
    (hu : ∀ x, u x = g (point p x)) (x : Segment) :
    fromInitial u x = initialMean g (point p x) := by
  rw [fromInitial_apply,initialMean]
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [hu,point_initial _ _ (by simpa using ht)]

theorem offset_apply (p : Plane) (x : Segment) : offset p x = space (point p x) := by
  rw [offset,ContinuousMap.smul_apply,ContinuousMap.sub_apply,first_apply,second_apply,
    smul_eq_mul,space]
  ring

namespace Samples

theorem mean (hw : Samples s f p) (x : Segment) :
    alongAxis 0 s.1 x = radialMean f.B 0 (point p x) := axis_eval 0 hw.B x

theorem inverse (hw : Samples s f p) (h : f.Solution γ ε) (hp : p ∈ square ε) (x : Segment) :
    Ring.inverse (alongAxis 0 s.1) x = (radialMean f.B 0 (point p x))⁻¹ := by
  have hU : IsUnit (alongAxis 0 s.1) :=
    (ContinuousMap.isUnit_iff_forall_ne_zero _).mpr fun y =>
      (hw.mean y).symm ▸ (h.mean_pos (point_mem hp y)).ne'
  have he := congrArg (fun u : Profile => u x) (Ring.inverse_mul_cancel _ hU)
  rw [ContinuousMap.mul_apply,ContinuousMap.one_apply,hw.mean] at he
  exact eq_inv_of_mul_eq_one_left he

theorem area (hw : Samples s f p) (h : f.Solution γ ε) (hp : p ∈ square ε) (x : Segment) :
    signedArea p s x = f.r (point p x) := by
  rw [signedArea,ContinuousMap.mul_apply,offset_apply,hw.mean,h.area_mean (point_mem hp x)]

theorem factor (hw : Samples s f p) (h : f.Solution γ ε) (hp : p ∈ square ε) (x : Segment) :
    coefficient p s x = f.E (point p x) := by
  simp only [coefficient,ContinuousMap.mul_apply,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    smul_eq_mul,exchange_apply,hw.B,hw.area h hp,hw.rate,point_swap,h.factor (point_mem hp x)]
  ring

theorem scalar (hw : Samples s f p) (h : f.Solution γ ε) (hp : p ∈ square ε) (x : Segment) :
    scalarSlope s x = f.T (point p x) := by
  have hg (y : Segment) : (alongAxis 0 s.1 * s.2.1) y =
      (radialMean f.B 0 * f.h) (point p y) := by
    rw [ContinuousMap.mul_apply,hw.mean,hw.jet,Pi.mul_apply]
  rw [scalarSlope,ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
    smul_eq_mul,hw.inverse h hp,axis_eval 1 hg,h.scalar_mean (point_mem hp x),div_eq_mul_inv,
    inv_pow,mul_assoc]

theorem constraint (hw : Samples s f p) (h : f.Solution γ ε) (hp : p ∈ square ε) (x : Segment) :
    focusing γ p s x = f.L (point p x) := by
  have hg (y : Segment) : (coefficient p s * (alongAxis 0 s.1 * scalarSlope s)^2) y =
      (f.E * (radialMean f.B 0 * f.T)^2) (point p y) := by
    simp only [ContinuousMap.mul_apply,ContinuousMap.pow_apply,hw.factor h hp,hw.mean,
      hw.scalar h hp,Pi.mul_apply,Pi.pow_apply]
  simp only [focusing,ContinuousMap.smul_apply,ContinuousMap.mul_apply,ContinuousMap.pow_apply,
    smul_eq_mul,hw.inverse h hp,axis_eval 2 hg,h.constraint_mean (point_mem hp x),
    offset_apply,div_eq_mul_inv,inv_pow,mul_assoc]

theorem source (hw : Samples s f p) (h : f.Solution γ ε) (hp : p ∈ square ε) (x : Segment) :
    scalarSource γ p s x = f.jetSource γ (point p x) := by
  simp only [scalarSource,ContinuousMap.sub_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
    ContinuousMap.pow_apply,smul_eq_mul,hw.factor h hp,hw.area h hp,hw.scalar h hp,hw.jet,hw.B,
    hw.rate,Fields.jetSource,mul_assoc]

theorem fixed (hw : Samples s f p) (h : f.Solution γ ε) (hp : p ∈ square ε)
    {d : Initial} {a : Plane} (ha : d.agrees a f ε) {B j : Argument → Profile}
    (hB : ∀ x, B (a,p) x = d.B (a,(point p x).2))
    (hj : ∀ x, j (a,p) x = d.h (a,(point p x).2)) :
    s = iterate γ B j ((a,p),s) := by
  have ht (x : Segment) : timeSpan p x = (point p x).1 + (point p x).2 := rfl
  have hg (x : Segment) : (s.1 * s.2.2) x = (f.B * f.L) (point p x) := by
    rw [ContinuousMap.mul_apply,hw.B,hw.rate,Pi.mul_apply]
  unfold iterate
  refine Prod.ext (ContinuousMap.ext fun x => ?_)
    (Prod.ext (ContinuousMap.ext fun x => ?_) (ContinuousMap.ext fun x => ?_))
  · have hx := point_mem hp x
    simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,hw.B,h.B_integral hx,
      (ha _ hx.2).1,hB,ht,initial_eval hg]
  · have hx := point_mem hp x
    simp only [ContinuousMap.add_apply,ContinuousMap.mul_apply,hw.jet,h.h_integral hx,
      (ha _ hx.2).2,hj,ht,initial_eval (hw.source h hp)]
  · exact (hw.rate x).trans (hw.constraint h hp x).symm

end Samples

end QG.Scalar.Geometry.Optical
