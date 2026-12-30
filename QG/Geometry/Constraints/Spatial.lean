import QG.Geometry.Constraints.Inversion
import QG.Geometry.Constraints.Momentum

/-! Finite spatial regularity of analytic germs with derivative weights.
One flat derivative raises the index by four, i.e. one power of ⟨x⟩. -/

noncomputable section
open Filter
open scoped Topology ContDiff
namespace QG.Geometry
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E]
  {d e n : ℕ} {f g : E → Function3}

def diff (i : Axis) (f : E → Function3) : E → Function3 :=
  fun y => partialD (f y) i

def smoothNear (f : E → Function3) : Prop :=
  ∀ᶠ y in 𝓝 (0 : E), ContDiff ℝ ∞ (f y)

theorem smoothNear.diff (hf : smoothNear f) (i : Axis) : smoothNear (diff i f) :=
  hf.mono fun _ h => (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem smoothNear.differentiable (hf : smoothNear f) :
    ∀ᶠ y in 𝓝 (0 : E), Differentiable ℝ (f y) :=
  hf.mono fun _ h => h.differentiable (by simp)

variable [NormedSpace ℝ E]

/-- A separate analytic radius is allowed at each order. The auxiliary
index n makes the inverse and square-root inductions finite. -/
def Profile : ℕ → ℕ → (E → Function3) → Prop
  | 0, d, f => smoothNear f ∧ Decay d f
  | n+1, d, f => smoothNear f ∧ Decay d f ∧ ∀ i, Profile n (d+4) (diff i f)

theorem Profile.smooth (hf : Profile n d f) : smoothNear f := by
  cases n <;> exact hf.1

theorem Profile.bound (hf : Profile n d f) : Decay d f := by
  cases n with
  | zero => exact hf.2
  | succ n => exact hf.2.1

theorem Profile.diff (hf : Profile (n+1) d f) (i : Axis) :
    Profile n (d+4) (Geometry.diff i f) := hf.2.2 i

theorem Profile.lower (hf : Profile (n+1) d f) : Profile n d f := by
  induction n generalizing d f with
  | zero => exact ⟨hf.smooth, hf.bound⟩
  | succ n ih => exact ⟨hf.smooth, hf.bound, fun i => ih (hf.diff i)⟩

theorem Profile.weaken (hf : Profile n d f) (h : e ≤ d) : Profile n e f := by
  induction n generalizing d e f with
  | zero => exact ⟨hf.smooth, hf.bound.weaken h⟩
  | succ n ih => exact ⟨hf.smooth, hf.bound.weaken h, fun i => ih (hf.diff i) (by omega)⟩

theorem Profile.congr (hf : Profile n d f) (he : f =ᶠ[𝓝 0] g) : Profile n d g := by
  have hs : smoothNear g := by
    filter_upwards [he, hf.smooth] with y hy h
    rwa [← hy]
  induction n generalizing d f g with
  | zero => exact ⟨hs, hf.bound.congr he⟩
  | succ n ih =>
    refine ⟨hs, hf.bound.congr he, fun i => ?_⟩
    exact ih (hf.diff i) (he.mono fun y hy => congrArg (fun p => partialD p i) hy) (hs.diff i)

theorem Profile.zero (n d : ℕ) : Profile n d (0 : E → Function3) := by
  have hs : smoothNear (0 : E → Function3) := .of_forall fun _ => contDiff_const
  induction n generalizing d with
  | zero => exact ⟨hs, Decay.zero d⟩
  | succ n ih =>
    refine ⟨hs, Decay.zero d, fun i => (ih _).congr (.of_forall fun y => ?_)⟩
    exact (partialD_zero i).symm

theorem Profile.const (n : ℕ) (r : ℝ) : Profile n 0 (fun (_ : E) (_ : Space3) => r) := by
  have hs : smoothNear (fun (_ : E) (_ : Space3) => r) := .of_forall fun _ => contDiff_const
  cases n with
  | zero => exact ⟨hs, Decay.const r⟩
  | succ n =>
    refine ⟨hs, Decay.const r, fun i => (Profile.zero _ _).congr (.of_forall fun y => ?_)⟩
    funext x
    simp [Geometry.diff, partialD]

theorem Profile.add (hf : Profile n d f) (hg : Profile n d g) :
    Profile n d (fun y x => f y x + g y x) := by
  induction n generalizing d f g with
  | zero => exact ⟨(hf.smooth.and hg.smooth).mono fun _ h => h.1.add h.2, hf.bound.add hg.bound⟩
  | succ n ih =>
    refine ⟨(hf.smooth.and hg.smooth).mono (fun _ h => h.1.add h.2), hf.bound.add hg.bound,
      fun i => ?_⟩
    apply (ih (hf.diff i) (hg.diff i)).congr
    filter_upwards [hf.smooth.differentiable, hg.smooth.differentiable] with y h₁ h₂
    funext x
    simp [Geometry.diff, partialD, fderiv_fun_add (h₁ x) (h₂ x)]

theorem Profile.sub (hf : Profile n d f) (hg : Profile n d g) :
    Profile n d (fun y x => f y x - g y x) := by
  induction n generalizing d f g with
  | zero => exact ⟨(hf.smooth.and hg.smooth).mono fun _ h => h.1.sub h.2, hf.bound.sub hg.bound⟩
  | succ n ih =>
    refine ⟨(hf.smooth.and hg.smooth).mono (fun _ h => h.1.sub h.2), hf.bound.sub hg.bound,
      fun i => ?_⟩
    apply (ih (hf.diff i) (hg.diff i)).congr
    filter_upwards [hf.smooth.differentiable, hg.smooth.differentiable] with y h₁ h₂
    funext x
    simp [Geometry.diff, partialD, fderiv_fun_sub (h₁ x) (h₂ x)]

theorem Profile.mul (hf : Profile n d f) (hg : Profile n e g) :
    Profile n (d+e) (fun y x => f y x * g y x) := by
  induction n generalizing d e f g with
  | zero => exact ⟨(hf.smooth.and hg.smooth).mono fun _ h => h.1.mul h.2, hf.bound.mul hg.bound⟩
  | succ n ih =>
    refine ⟨(hf.smooth.and hg.smooth).mono (fun _ h => h.1.mul h.2), hf.bound.mul hg.bound,
      fun i => ?_⟩
    have h₁ := ih hf.lower (hg.diff i)
    have h₂ := ih hg.lower (hf.diff i)
    rw [← Nat.add_assoc] at h₁
    rw [← Nat.add_assoc, Nat.add_comm e d] at h₂
    apply (h₁.add h₂).congr
    filter_upwards [hf.smooth.differentiable, hg.smooth.differentiable] with y fy gy
    funext x
    exact (partialD_mul (fy x) (gy x) i).symm

theorem Profile.mul_left (hf : Profile n 0 f) (hg : Profile n d g) :
    Profile n d (fun y x => f y x * g y x) := by
  simpa only [Nat.zero_add] using hf.mul hg

theorem Profile.mul_right (hf : Profile n d f) (hg : Profile n 0 g) :
    Profile n d (fun y x => f y x * g y x) := hf.mul hg

theorem Profile.sum {ι : Type*} {u : ι → E → Function3} (s : Finset ι)
    (h : ∀ i ∈ s, Profile n d (u i)) : Profile n d (fun y x => ∑ i ∈ s, u i y x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Profile.zero n d
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Profile.prod {ι : Type*} {u : ι → E → Function3} (s : Finset ι)
    (h : ∀ i ∈ s, Profile n 0 (u i)) : Profile n 0 (fun y x => ∏ i ∈ s, u i y x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact Profile.const n 1
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (by simp)).mul_left (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Profile.div_const (hf : Profile n d f) (r : ℝ) :
    Profile n d (fun y x => f y x / r) := by
  simp only [div_eq_mul_inv]
  exact hf.mul_right (Profile.const _ _)

theorem Profile.inv (hf : Profile n 0 f) (h : ∀ x, f 0 x = 1) :
    Profile n 0 (fun y x => (f y x)⁻¹) := by
  have hp := hf.bound.positive h
  have hs : smoothNear (fun y x => (f y x)⁻¹) :=
    (hf.smooth.and hp).mono fun _ hy => hy.1.inv (fun x => (hy.2 x).ne')
  induction n with
  | zero => exact ⟨hs, hf.bound.inv h⟩
  | succ n ih =>
    refine ⟨hs, hf.bound.inv h, fun i => ?_⟩
    have hb := ih hf.lower
    apply ((Profile.const _ (-1)).mul_left (hb.mul_left (hb.mul_left (hf.diff i)))).congr
    filter_upwards [hf.smooth.differentiable, hp] with y hy hpos
    funext x
    have hd := (hasDerivAt_inv (hpos x).ne').comp_hasFDerivAt x (hy x).hasFDerivAt
    rw [show Geometry.diff i (fun y x => (f y x)⁻¹) y x =
      fderiv ℝ ((fun r : ℝ => r⁻¹) ∘ f y) x (axis i) by rfl, hd.fderiv]
    simp [Geometry.diff, partialD]
    ring

theorem Profile.sqrt (hf : Profile n 0 f) (h : ∀ x, f 0 x = 1) :
    Profile n 0 (fun y x => Real.sqrt (f y x)) := by
  have hp := hf.bound.positive h
  have hs : smoothNear (fun y x => Real.sqrt (f y x)) :=
    (hf.smooth.and hp).mono fun _ hy => hy.1.sqrt (fun x => (hy.2 x).ne')
  induction n with
  | zero => exact ⟨hs, hf.bound.sqrt h⟩
  | succ n ih =>
    refine ⟨hs, hf.bound.sqrt h, fun i => ?_⟩
    have hb := (ih hf.lower).inv (fun x => by simp [h])
    apply ((Profile.const _ (1/2)).mul_left (hb.mul_left (hf.diff i))).congr
    filter_upwards [hf.smooth.differentiable, hp] with y hy hpos
    funext x
    have hd := (hy x).hasFDerivAt.sqrt (hpos x).ne'
    simp [Geometry.diff, partialD, hd.fderiv, div_eq_mul_inv]
    ring

/-- Free TT and scalar components on an arbitrary finite plane have
every profile. The topology needed on the source is only finite dimensional. -/
theorem test_profile [FiniteDimensional ℝ E] (L : E →ₗ[ℝ] Test) (n d : ℕ) :
    Profile n d (fun y => ⇑(L y)) := by
  have hs (L : E →ₗ[ℝ] Test) : smoothNear (fun y => ⇑(L y)) :=
    .of_forall fun y => (L y).smooth ⊤
  have hb (L : E →ₗ[ℝ] Test) (d : ℕ) : Decay d (fun y => ⇑(L y)) := by
    let A := SchwartzMap.toBoundedContinuousFunctionCLM ℝ Space3 ℝ ∘L
      (weightTest (d / 4 : ℝ) ∘L L.toContinuousLinearMap)
    refine ⟨A, A.analyticAt _, .of_forall fun y x => ?_⟩
    change L y x = weight d x * weightTest ((d : ℝ) / 4) (L y) x
    rw [weightTest_apply, weight, ← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity), show -((d : ℝ) / 4) / 2 + 1 / 2 * (d / 4) = 0 by ring,
      Real.rpow_zero, one_mul]
  induction n generalizing L d with
  | zero => exact ⟨hs L, hb L d⟩
  | succ n ih =>
    exact ⟨hs L, hb L d, fun i => ih ((testD i).toLinearMap.comp L) _⟩

theorem Profile.of_derivatives (hs : smoothNear f)
    (h : ∀ a : List Axis, a.length ≤ n →
      Decay (d + 4*a.length) (fun y => spatialDerivative (f y) a)) :
    Profile n d f := by
  have hb : Decay d f := h [] (by simp)
  induction n generalizing d f with
  | zero => exact ⟨hs, hb⟩
  | succ n ih =>
    refine ⟨hs, hb, fun i => ?_⟩
    have he (a : List Axis) (ha : a.length ≤ n) :
        Decay (d+4 + 4*a.length) (fun y => spatialDerivative (Geometry.diff i f y) a) := by
      have ht := h (a ++ [i]) (by simpa using ha)
      rw [List.length_append, List.length_singleton, show d + 4 * (a.length + 1) =
        d + 4 + 4 * a.length by omega] at ht
      simpa only [spatialDerivative, List.foldr_append, List.foldr_cons, List.foldr_nil,
        Geometry.diff] using ht
    exact ih (hs.diff i) he (he [] (by simp))

end QG.Geometry
