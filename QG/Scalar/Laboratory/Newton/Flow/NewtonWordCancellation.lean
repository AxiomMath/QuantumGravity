import QG.Scalar.Laboratory.Newton.Flow.NewtonVelocityAccuracy

/-! Skew cancellation of the principal Hamiltonian term on a spatial word. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open QG.Scalar.Geometry (x_add)

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- With `w` the word, `u` the interaction gradient word, and `l` its
linearized term, the Hamiltonian velocity pairs with `w + l` only through
the remainder `u - l`. -/
theorem newton_word_cancellation {w u l : Amp}
    (hw : SmoothEnergy w) (hu : SmoothEnergy u) (hl : SmoothEnergy l) :
    trialWeakPhasePair (newtonPoint w + newtonPoint l) (newtonPoint (vectorField (w + u))) =
      trialWeakPhasePair (newtonPoint w + newtonPoint l) (newtonPoint (vectorField (u - l))) := by
  have hp : SmoothEnergy (w + l) := fun k => x_add (hw k) (hl k)
  have he : SmoothEnergy (u - l) := fun k => x_sub (hu k) (hl k)
  have hvp := (newton_vector_smooth hp) 2
  have hve := (newton_vector_smooth he) 2
  have hSplit : vectorField (w + u) = vectorField (w + l) + vectorField (u - l) := by
    funext k i
    simp only [vectorField, Pi.add_apply, Pi.sub_apply]
    ring
  have hSkew :
      trialWeakPhasePair (newtonPoint (w + l)) (newtonPoint (vectorField (w + l))) = 0 := by
    rw [newton_point_eq (hp 2), newton_point_eq hvp, trialWeakPhasePair_physical]
    linarith only [vectorField_pair_skew (w + l) (w + l)]
  rw [← newton_point_add (hw 2) (hl 2), hSplit, newton_point_add hvp hve, map_add, hSkew,
    zero_add]

end QG.Scalar.Laboratory
