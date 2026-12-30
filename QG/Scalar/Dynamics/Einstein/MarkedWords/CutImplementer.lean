import QG.Scalar.Geometry.Flow.Composition
import QG.Scalar.Fields.Operators.Continuity

noncomputable section
open MeasureTheory

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson
open private boundedReal_amp from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false

/-- The unitary carries the displacements with the inverse action of
the cut tangent on their labels. -/
def ImplementsCut {H : Hilbert} (S : Sectors H) (U : Unitary H H) (R : ScalarModel.Tangent) : Prop :=
  ∀ f, Amplitude f → ∀ (s : ℝ) v,
    S.displacement (s • f) (U v) = U (S.displacement (s • R.inverse f) v)

variable {H : Hilbert} {S : Sectors H} {U U' : Unitary H H} {R R' : ScalarModel.Tangent}

theorem ImplementsCut.trans (h : ImplementsCut S U R) (h' : ImplementsCut S U' R') :
    ImplementsCut S (U.trans U') (Geometry.tangentComp R R') := by
  intro f hf s v
  have hf' : Amplitude (R'.inverse f) := boundedReal_amp R'.continuous.2 hf
  change S.displacement (s • f) (U' (U v)) =
    U' (U (S.displacement (s • R.inverse (R'.inverse f)) v))
  rw [h' f hf s (U v), h (R'.inverse f) hf' s v]

theorem ImplementsCut.symm (h : ImplementsCut S U R) :
    ImplementsCut S U.symm (Geometry.tangentInv R) := by
  intro f hf s v
  have hd : Amplitude (R.direct f) := boundedReal_amp R.continuous.1 hf
  have hi : Amplitude (R.inverse (R.direct f)) := boundedReal_amp R.continuous.2 hd
  have hDisp := S.displacement_congr (Fields.line_valid hi s) (Fields.line_valid hf s)
    (((R.onto f hf).2).const_smul s)
  have hConj := h (R.direct f) hd s (U.symm v)
  rw [U.apply_symm_apply, hDisp] at hConj
  change S.displacement (s • f) (U.symm v) = U.symm (S.displacement (s • R.direct f) v)
  rw [hConj, U.symm_apply_apply]

theorem ImplementsCut.phase (h : ImplementsCut S U R) {V : Unitary H H} {z : ℂ}
    (he : ∀ v, V v = z • U v) : ImplementsCut S V R := by
  intro f hf s v
  rw [he v, map_smul, h f hf s v, ← he]

end QG.Scalar.Dynamics.Einstein
