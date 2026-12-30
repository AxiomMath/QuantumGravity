import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelJets

/-! Zero prices for a smooth Newton kernel that vanishes near the test point. -/

noncomputable section

open Filter
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open Scattering Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

private theorem zero_jets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {x : E} {f : E → F} (hf : ContDiff ℝ ∞ f) (hzero : f =ᶠ[𝓝 x] fun _ => 0) :
    NewtonJets k x f 0 := by
  refine ⟨hf, fun i _ => ?_⟩
  rw [(hzero.iteratedFDeriv ℝ i).self_of_nhds]
  cases i with
  | zero => rw [norm_iteratedFDeriv_zero, norm_zero]
  | succ i => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]

private theorem kernel_zero {k : ℕ} {x : E} {f : E → ℝ}
    (hzero : f =ᶠ[𝓝 x] fun _ => 0) (hValue : ContDiff ℝ ∞ f)
    (hGradient : ContDiff ℝ ∞ (newtonGradient f))
    (hFirst : ∀ v, ContDiff ℝ ∞ (fun z => fderiv ℝ f z v))
    (hSecond : ∀ v w, ContDiff ℝ ∞ (fun z => fderiv ℝ (fderiv ℝ f) z v w)) :
    NewtonKernelJets k x f 0 0 0 := by
  change f =ᶠ[𝓝 x] (0 : E → ℝ) at hzero
  have hf₁ : fderiv ℝ f =ᶠ[𝓝 x] (0 : E → E →L[ℝ] ℝ) := by
    simpa only [fderiv_zero] using hzero.fderiv (𝕜 := ℝ)
  have hf₂ : fderiv ℝ (fderiv ℝ f) =ᶠ[𝓝 x] (0 : E → E →L[ℝ] E →L[ℝ] ℝ) := by
    simpa only [fderiv_zero] using hf₁.fderiv (𝕜 := ℝ)
  have hgrad : newtonGradient f =ᶠ[𝓝 x] fun _ => 0 :=
    hf₁.mono fun z hz => by
      change fderiv ℝ f z = 0 at hz
      simp only [newtonGradient, hz, map_zero]
  refine ⟨?_, zero_jets hValue hzero, zero_jets hGradient hgrad, ?_, ?_, le_rfl⟩
  · have hx : newtonGradient f x = 0 := hgrad.self_of_nhds
    rw [hx, map_zero]
    exact (hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hzero
  · intro v
    have hv : (fun z => fderiv ℝ f z v) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hf₁] with z hz
      change fderiv ℝ f z = 0 at hz
      rw [hz, zero_apply]
    simpa only [zero_mul] using (zero_jets (k := k) (hFirst v) hv)
  · intro v w
    have hvw : (fun z => fderiv ℝ (fderiv ℝ f) z v w) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hf₂] with z hz
      change fderiv ℝ (fderiv ℝ f) z = 0 at hz
      rw [hz, zero_apply, zero_apply]
    simpa only [zero_mul] using (zero_jets (k := k) (hSecond v w) hvw)

theorem newton_kernel_const_zero (k : ℕ) (x : E) :
    NewtonKernelJets k x (fun _ => 0) 0 0 0 := by
  have hf₁ : fderiv ℝ (fun _ : E => (0 : ℝ)) = 0 := fderiv_fun_const 0
  have hgrad : newtonGradient (fun _ : E => 0) = fun _ => 0 := by
    funext z
    simp only [newtonGradient, fderiv_const_apply, map_zero]
  refine kernel_zero Filter.EventuallyEq.rfl contDiff_const ?_ ?_ ?_
  · rw [hgrad]
    exact contDiff_const
  · intro v
    simp only [hf₁, Pi.zero_apply, zero_apply]
    exact contDiff_const
  · intro v w
    simp only [hf₁, fderiv_zero, Pi.zero_apply, zero_apply]
    exact contDiff_const

/-- A jet witness at any point supplies global smoothness. At a point
where the function vanishes on a neighbourhood all its kernel prices are zero. -/
theorem newton_kernel_zero_of_eventuallyEq {k : ℕ} {x : E} {f : E → ℝ}
    (h : ∃ z A B C, NewtonKernelJets k z f A B C) (hzero : f =ᶠ[𝓝 x] fun _ => 0) :
    NewtonKernelJets k x f 0 0 0 := by
  obtain ⟨_, _, _, _, hf⟩ := h
  exact kernel_zero hzero hf.value.smooth hf.gradient.smooth
    (fun v => (hf.first v).smooth) (fun v w => (hf.second v w).smooth)

end QG.Scalar.Laboratory
