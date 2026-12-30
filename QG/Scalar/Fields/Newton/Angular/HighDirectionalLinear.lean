import QG.Scalar.Fields.Newton.Angular.HighDirectionalJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelLinear

/-! Linear rules for directional Newton jets with weak test slots. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields.HighDirectionalJets

open QG.Scalar.Laboratory Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private abbrev E := ↥freeSpace

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ} {u : P} {T : P →L[ℝ] E} {d C D : ℝ} {f g : E → ℝ}

theorem const_mul (h : HighDirectionalJets k u T d f C) (a : ℝ) :
    HighDirectionalJets k u T d (fun z => a * f z) (|a| * C) := by
  have hFirst : fderiv ℝ (fun z => a * f z) = fun z => a • fderiv ℝ f z :=
    funext fun z => fderiv_fun_const_smul (h.smooth.differentiable (by simp) z) a
  have hSecond : fderiv ℝ (fderiv ℝ (fun z => a * f z)) =
      fun z => a • fderiv ℝ (fderiv ℝ f) z := by
    rw [hFirst]
    exact funext fun z => fderiv_fun_const_smul
      ((h.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z) a
  refine ⟨h.smooth.const_smul a, h.value.const_smul a, ?_, ?_⟩
  · intro v hv
    simpa only [hFirst, smul_apply] using (h.first v hv).const_smul a
  · intro v w hv hw
    simpa only [hSecond, smul_apply] using (h.second v w hv hw).const_smul a

theorem add (hf : HighDirectionalJets k u T d f C) (hg : HighDirectionalJets k u T d g D) :
    HighDirectionalJets k u T d (fun z => f z + g z) (C + D) := by
  have df := hf.smooth.differentiable (by simp)
  have dg := hg.smooth.differentiable (by simp)
  have ddf := (hf.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have ddg := (hg.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hFirst : fderiv ℝ (fun z => f z + g z) = fun z => fderiv ℝ f z + fderiv ℝ g z :=
    funext fun z => fderiv_fun_add (df z) (dg z)
  have hSecond : fderiv ℝ (fderiv ℝ (fun z => f z + g z)) =
      fun z => fderiv ℝ (fderiv ℝ f) z + fderiv ℝ (fderiv ℝ g) z := by
    rw [hFirst]
    exact funext fun z => fderiv_fun_add (ddf z) (ddg z)
  refine ⟨hf.smooth.add hg.smooth, hf.value.add hg.value, ?_, ?_⟩
  · intro v hv
    simpa only [hFirst, add_apply] using (hf.first v hv).add (hg.first v hv)
  · intro v w hv hw
    simpa only [hSecond, add_apply] using (hf.second v w hv hw).add (hg.second v w hv hw)

theorem sub (hf : HighDirectionalJets k u T d f C) (hg : HighDirectionalJets k u T d g D) :
    HighDirectionalJets k u T d (fun z => f z - g z) (C + D) := by
  simpa only [abs_neg, abs_one, one_mul, neg_one_mul, sub_eq_add_neg] using
    hf.add (hg.const_mul (-1))

end QG.Scalar.Fields.HighDirectionalJets
