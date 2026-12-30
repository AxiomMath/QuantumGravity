import QG.Scalar.Fields.Newton.Angular.HighDirectionalJets
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelProduct

/-! The product of directional Newton jets, including the two weak slots. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields.HighDirectionalJets

open QG.Scalar.Laboratory Geometry.Dirichlet
open private product_first product_second from QG.Scalar.Laboratory.Newton.Flow.NewtonKernelProduct

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private abbrev E := ↥freeSpace

/-- Each of the two weak derivatives can fall on either scalar factor.
The remaining directional derivatives have the usual Newton jet price. -/
theorem mul {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {k : ℕ} {u : P} {T : P →L[ℝ] E} {d C D : ℝ} {f g : E → ℝ}
    (hf : HighDirectionalJets k u T d f C) (hg : HighDirectionalJets k u T d g D) :
    HighDirectionalJets k u T d (fun z => f z * g z) (4 * (2 : ℝ)^k * C * D) := by
  let J := (2 : ℝ)^k * C * D
  have hC := hf.value.nonneg
  have hD := hg.value.nonneg
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hPrice (a : ℝ) (ha : a ≤ 4) : a * J ≤ 4 * (2 : ℝ)^k * C * D := by
    calc
      _ ≤ 4 * J := mul_le_mul_of_nonneg_right ha hJ
      _ = _ := by dsimp only [J]; ring
  refine ⟨hf.smooth.mul hg.smooth, (hf.value.mul hg.value).mono ?_, ?_, ?_⟩
  · simpa only [J, one_mul] using hPrice 1 (by norm_num)
  · intro v hv
    change NewtonJets k u ((fun z : E => fderiv ℝ (fun x => f x * g x) z v) ∘ T) _
    rw [product_first (hf.smooth.differentiable (by simp)) (hg.smooth.differentiable (by simp)) v]
    refine ((hf.value.mul (hg.first v hv)).add (hg.value.mul (hf.first v hv))).mono ?_
    calc
      _ = 2 * J := by dsimp only [J]; ring
      _ ≤ _ := hPrice 2 (by norm_num)
  · intro v w hv hw
    change NewtonJets k u ((fun z : E => fderiv ℝ (fderiv ℝ (fun x => f x * g x)) z v w) ∘ T) _
    rw [product_second hf.smooth hg.smooth v w]
    convert ((hf.value.mul (hg.second v w hv hw)).add (hg.value.mul (hf.second v w hv hw))).add
      (((hf.first v hv).mul (hg.first w hw)).add ((hg.first v hv).mul (hf.first w hw))) using 1
    · funext p
      simp only [Function.comp_apply]
    · ring

end QG.Scalar.Fields.HighDirectionalJets
