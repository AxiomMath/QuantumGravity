import QG.Geometry.Constraints.Variations
import QG.Geometry.Constraints.Leading

/-! Pointwise first variations on a real parameter plane. The functions
need only agree on some neighborhood of the origin. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → Function3} {a b : Function3} {d n : ℕ} {z : E}

def first (z : E) (f : E → Function3) : Function3 :=
  variation f (fun _ : Fin 1 => z)

def Tangent (z : E) (f : E → Function3) (a : Function3) : Prop :=
  ∀ x, HasDerivAt (fun t : ℝ => f (t • z) x) (a x) 0

theorem Decay.tangent (hf : Decay d f) (z : E) : Tangent z f (first z f) := by
  intro x
  have h := hf.eval x
  have hd := (analytic_ray h z).differentiableAt.hasDerivAt
  rw [ray_deriv h z] at hd
  simpa only [first, variation, iteratedFDeriv_one_apply] using hd

theorem Profile.tangent (hf : Profile n d f) (z : E) : Tangent z f (first z f) :=
  hf.bound.tangent z

theorem Tangent.unique (ha : Tangent z f a) (hb : Tangent z f b) : a = b :=
  funext fun x => (ha x).unique (hb x)

theorem Tangent.congr (ha : Tangent z f a) (he : f =ᶠ[𝓝 0] g) : Tangent z g a := by
  intro x
  have ht : Tendsto (fun t : ℝ => t • z) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' _ _ (zero_smul ℝ z)
  exact (ha x).congr_of_eventuallyEq ((ht.eventually he).mono fun _ h => congrFun h.symm x)

theorem Tangent.zero_of_eventually_zero (ha : Tangent z f a) (he : f =ᶠ[𝓝 0] 0) : a = 0 :=
  (ha.congr he).unique (fun _ => hasDerivAt_const _ _)

theorem Tangent.diff (ha : Tangent z f a) (hf : Profile (n+1) d f) (i : Axis) :
    Tangent z (Geometry.diff i f) (partialD a i) := by
  rw [ha.unique (hf.tangent z), first, (hf.spatial_variation _).2 i]
  exact (hf.diff i).tangent z

theorem Tangent.const (z : E) (a : Function3) : Tangent z (fun _ => a) 0 :=
  fun _ => hasDerivAt_const _ _

theorem Tangent.add (ha : Tangent z f a) (hb : Tangent z g b) :
    Tangent z (fun y x => f y x + g y x) (fun x => a x + b x) :=
  fun x => (ha x).add (hb x)

theorem Tangent.sub (ha : Tangent z f a) (hb : Tangent z g b) :
    Tangent z (fun y x => f y x - g y x) (fun x => a x - b x) :=
  fun x => (ha x).sub (hb x)

theorem Tangent.scale (ha : Tangent z f a) (r : ℝ) :
    Tangent z (fun y x => r * f y x) (fun x => r * a x) :=
  fun x => (ha x).const_mul r

theorem Tangent.scale_right (ha : Tangent z f a) (r : ℝ) :
    Tangent z (fun y x => f y x * r) (fun x => a x * r) :=
  fun x => (ha x).mul_const r

theorem Tangent.div_const (ha : Tangent z f a) (r : ℝ) :
    Tangent z (fun y x => f y x / r) (fun x => a x / r) :=
  fun x => (ha x).div_const r

theorem Tangent.mul (ha : Tangent z f a) (hb : Tangent z g b) :
    Tangent z (fun y x => f y x * g y x) (fun x => a x * g 0 x + f 0 x * b x) := by
  intro x
  simpa only [zero_smul] using! (ha x).mul (hb x)

theorem Tangent.mul_left (ha : Tangent z f a) (hf : ∀ x, f 0 x = 0)
    (hg : Profile n d g) :
    Tangent z (fun y x => g y x * f y x) (fun x => g 0 x * a x) := by
  simpa only [hf, mul_zero, zero_add] using (hg.tangent z).mul ha

theorem Tangent.mul_right (ha : Tangent z f a) (hf : ∀ x, f 0 x = 0)
    (hg : Profile n d g) :
    Tangent z (fun y x => f y x * g y x) (fun x => a x * g 0 x) := by
  simpa only [hf, zero_mul, add_zero] using ha.mul (hg.tangent z)

theorem Tangent.sum {ι : Type*} {u : ι → E → Function3} {v : ι → Function3} (s : Finset ι)
    (h : ∀ i ∈ s, Tangent z (u i) (v i)) :
    Tangent z (fun y x => ∑ i ∈ s, u i y x) (fun x => ∑ i ∈ s, v i x) := by
  intro x
  exact HasDerivAt.fun_sum fun i hi => h i hi x

theorem profile_linear {u : E → Test} (z : E)
    (h : ∀ (t : ℝ) x, u (t • z) x = t * u z x) :
    Tangent z (fun y => ⇑(u y)) (u z) := by
  intro x
  simp_rw [h]
  simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (u z x)

end QG.Geometry
