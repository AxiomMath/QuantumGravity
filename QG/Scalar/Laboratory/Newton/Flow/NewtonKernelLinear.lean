import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelJets

/-! Linear rules for the strong and weak Newton kernel jets. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Laboratory

open Scattering Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

namespace NewtonKernelJets

variable {k : ℕ} {x : E} {f g : E → ℝ} {A B C D P Q : ℝ}

theorem add (hf : NewtonKernelJets k x f A B C) (hg : NewtonKernelJets k x g D P Q) :
    NewtonKernelJets k x (fun z => f z + g z) (A + D) (B + P) (C + Q) := by
  have df := hf.value.smooth.differentiable (by simp)
  have dg := hg.value.smooth.differentiable (by simp)
  have ddf := (hf.value.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have ddg := (hg.value.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hfirst : fderiv ℝ (fun z => f z + g z) = fun z => fderiv ℝ f z + fderiv ℝ g z :=
    funext fun z => fderiv_fun_add (df z) (dg z)
  have hgradient : newtonGradient (fun z => f z + g z) =
      fun z => newtonGradient f z + newtonGradient g z := by
    funext z
    simp only [newtonGradient, hfirst, map_add]
  refine ⟨?_, hf.value.add hg.value, ?_, ?_, ?_, add_nonneg hf.nonneg hg.nonneg⟩
  · simpa only [hgradient, map_add] using hf.derivative.fun_add hg.derivative
  · rw [hgradient]
    exact hf.gradient.add hg.gradient
  · intro v
    simpa only [hfirst, add_apply, add_mul] using (hf.first v).add (hg.first v)
  · intro v w
    have hsecond : fderiv ℝ (fderiv ℝ (fun z => f z + g z)) =
        fun z => fderiv ℝ (fderiv ℝ f) z + fderiv ℝ (fderiv ℝ g) z := by
      rw [hfirst]
      exact funext fun z => fderiv_fun_add (ddf z) (ddg z)
    simpa only [hsecond, add_apply, add_mul] using
      (hf.second v w).add (hg.second v w)

theorem const_mul (hf : NewtonKernelJets k x f A B C) (a : ℝ) :
    NewtonKernelJets k x (fun z => a * f z) (|a| * A) (|a| * B) (|a| * C) := by
  have df := hf.value.smooth.differentiable (by simp)
  have ddf := (hf.value.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hfirst : fderiv ℝ (fun z => a * f z) = fun z => a • fderiv ℝ f z :=
    funext fun z => fderiv_fun_const_smul (df z) a
  have hgradient : newtonGradient (fun z => a * f z) =
      fun z => a • newtonGradient f z := by
    funext z
    simp only [newtonGradient, hfirst, map_smul]
  refine ⟨?_, hf.value.const_smul a, ?_, ?_, ?_, mul_nonneg (abs_nonneg a) hf.nonneg⟩
  · simpa only [hgradient, map_smul] using hf.derivative.const_mul a
  · rw [hgradient]
    exact hf.gradient.const_smul a
  · intro v
    simpa only [hfirst, smul_apply, mul_assoc] using
      (hf.first v).const_smul a
  · intro v w
    have hsecond : fderiv ℝ (fderiv ℝ (fun z => a * f z)) =
        fun z => a • fderiv ℝ (fderiv ℝ f) z := by
      rw [hfirst]
      exact funext fun z => fderiv_fun_const_smul (ddf z) a
    simpa only [hsecond, smul_apply, mul_assoc] using
      (hf.second v w).const_smul a

theorem sub (hf : NewtonKernelJets k x f A B C) (hg : NewtonKernelJets k x g D P Q) :
    NewtonKernelJets k x (fun z => f z - g z) (A + D) (B + P) (C + Q) := by
  simpa only [abs_neg, abs_one, one_mul, neg_one_mul, sub_eq_add_neg] using
    hf.add (hg.const_mul (-1))

end NewtonKernelJets

end QG.Scalar.Laboratory
