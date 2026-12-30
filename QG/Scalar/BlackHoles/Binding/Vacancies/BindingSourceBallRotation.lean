import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBall
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation

/-! Physical rest covariance after restricting the total momentum to its
recoil ball. The internal action retains every centred shell and spin. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.Scalar.Binding.BindingSourceBall (sourceOnBall sourceOnBall_ae)
open QG.Scalar.Binding.BindingInternalRotation (representation sourceBundle_boost_ae)
open private bindingHaarMomentumRotation_preserving from QG.Scalar.BlackHoles.Binding.Vacancies.BindingHaarLift

namespace QG.Scalar.Binding.BindingSourceBallRotation

variable {c : Constants} (x : Realized c) (r : ℝ) (Q : Submodule ℂ x.H.E)
    (hQ : Q ≤ BindingFixedSource.source x)
    (hball : ∀ v : Q, RowMomentum.cut x (Metric.ball 0 r) v.val = v.val)

/-- On the restricted Lebesgue ball, the image of a rest-rotated source is the
inverse momentum pullback with the physical internal rotation. -/
theorem sourceOnBall_boost (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) (v w : Q)
    (hw : w.val = x.F.boost A v.val) :
    sourceOnBall x r Q hQ hball w =
      bindingHaarMomentumRotation representation (vacancyLorentzRotation A hA)
        (sourceOnBall x r Q hQ hball v) := by
  let R := vacancyLorentzRotation A hA
  let V := Submodule.inclusion hQ v
  have hW : (⟨x.F.boost A V.val,
      BindingSourceRotation.boost_mem_source x A hA V⟩ : BindingFixedSource.source x) =
      Submodule.inclusion hQ w := Subtype.ext hw.symm
  have hphysical := sourceBundle_boost_ae x A hA V
  rw [hW] at hphysical
  have hpull := (bindingHaarMomentumRotation_preserving r R).quasiMeasurePreserving.ae
    (sourceOnBall_ae x r Q hQ hball v)
  apply Lp.ext
  filter_upwards [sourceOnBall_ae x r Q hQ hball w,
    hphysical.filter_mono (ae_mono Measure.restrict_le_self),
    bindingHaarMomentumRotation_ae representation R (sourceOnBall x r Q hQ hball v),
    hpull] with p h₁ h₂ h₃ h₄
  exact h₁.trans (h₂.trans ((congrArg (representation (vacancySpatialRotationMatrix R)) h₄).symm.trans h₃.symm))

/-- The recoil source embedding intertwines the actual rest rotation whenever
it preserves the chosen source subspace. -/
theorem intertwines (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (hrot : MapsTo (x.F.boost A) (Q : Set x.H.E) Q) :
    Function.Semiconj (sourceOnBall x r Q hQ hball)
      (fun v : Q => ⟨x.F.boost A v.val, hrot v.property⟩)
      (bindingHaarMomentumRotation representation (vacancyLorentzRotation A hA)) :=
  fun v => sourceOnBall_boost x r Q hQ hball A hA v _ rfl

end QG.Scalar.Binding.BindingSourceBallRotation
