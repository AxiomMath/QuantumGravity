import QG.Scalar.Laboratory.Newton.Flow.NewtonLinearizedAxis
import QG.Scalar.Laboratory.Newton.Flow.NewtonSpatialRemainder

/-! The differentiated spatial remainder and its exact Hessian term. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open private spatialAxis_sub from QG.Scalar.Geometry.Flow.LinearizedAxis

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- One more spatial derivative of the word remainder gives the
longer-word remainder and subtracts the derivative of the Hessian
in the new spatial direction. -/
theorem newton_word_remainder_axis {f : E → ℝ} (hf : NewtonKernelPair f)
    (hSmooth : ContDiff ℝ ∞ (newtonGradient f)) (hInvariant : ∀ b x, f (newtonTranslate b x) = f x)
    {y g l : Amp} (hy : SmoothEnergy y) (hg : SmoothEnergy g) (hl : SmoothEnergy l)
    (hgRep : trialStrongPoint (hg 2) = newtonGradient f (trialStrongPoint (hy 2)))
    {n : ℕ} (a : Fin n → Axis)
    (hlRep : trialStrongPoint (hl 2) = fderiv ℝ (newtonGradient f) (trialStrongPoint (hy 2))
      (trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1)) (j : Axis) :
    let x := trialStrongPoint (hy 2)
    let hDiff : SmoothEnergy (spatialWord a g - l) := fun m =>
      x_sub (spatialWord_bound m a (hg (m + n))).1 (hl m)
    trialStrongPoint (spatialAxis_smooth 2 j hDiff).1 =
      (iteratedFDeriv ℝ (n + 1) (fun b => newtonTranslate b (newtonGradient f x)) 0
          (axis ∘ Fin.cons j a) -
        fderiv ℝ (newtonGradient f) x
          (trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy (Fin.cons j a)).1)) -
      iteratedFDeriv ℝ 2 (newtonGradient f) x
        ![trialStrongPoint (spatialAxis_smooth 2 j hy).1,
          trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy a).1] := by
  let hDiff : SmoothEnergy (spatialWord a g - l) := fun m =>
    x_sub (spatialWord_bound m a (hg (m + n))).1 (hl m)
  have hv : SmoothEnergy (spatialWord a y) := fun m => (spatialWord_bound m a (hy (m + n))).1
  have hSub : spatialAxis j (spatialWord a g - l) =
      spatialWord (Fin.cons j a) g - spatialAxis j l := by
    rw [spatialAxis_sub, spatialWord_cons]
  have hSubPoint : trialStrongPoint (spatialAxis_smooth 2 j hDiff).1 =
      trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hg (Fin.cons j a)).1 -
        trialStrongPoint (spatialAxis_smooth 2 j hl).1 := by
    apply Subtype.ext
    exact (congrArg (coordinates 2) hSub).trans (coordinates_sub
      (spatialWord_iteratedFDeriv (m := 2) hg (Fin.cons j a)).1 (spatialAxis_smooth 2 j hl).1)
  have hWord := newton_translate_iteratedFDeriv hg (Fin.cons j a)
  rw [hgRep] at hWord
  have hLinearized := newton_linearization_spatialAxis hf hSmooth hInvariant hy hv hl hlRep j
  have hAxisWord : trialStrongPoint (spatialAxis_smooth 2 j hv).1 =
      trialStrongPoint (spatialWord_iteratedFDeriv (m := 2) hy (Fin.cons j a)).1 :=
    Subtype.ext (congrArg (coordinates 2) (spatialWord_cons j a y).symm)
  dsimp only at hLinearized ⊢
  rw [hSubPoint, ← hWord, hLinearized, hAxisWord]
  abel

end QG.Scalar.Laboratory
