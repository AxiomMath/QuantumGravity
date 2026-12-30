import QG.Scalar.Laboratory.Communication.Controllers.FrameRest
import QG.Scalar.Laboratory.Communication.Controllers.InteractionMate

/-! The full momentum selector commutes with the physical laboratory symmetries. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab
open QG.Scalar.Binding (vacancyLorentzRotation vacancyShellIsometry vacancyShellIsometry_apply
  vacancyShellIsometry_measurePreserving)
open private labelSectors from QG.Scalar.Laboratory.Controls.LabFrameSynthesis
open private translation translation_apply from QG.Scalar.Laboratory.Dials.LabTriangleMoved
open private selected_wave_rest wave_rest_rotated from QG.Scalar.Laboratory.Communication.Controllers.FrameRest
open private frameSelection_mate from QG.Scalar.Laboratory.Communication.Controllers.FrameMate
open private spatialTranslation_wave translation_sign from QG.Scalar.Laboratory.Communication.Controllers.InteractionSign
open private translation_mate from QG.Scalar.Laboratory.Communication.Controllers.InteractionMate

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j : ℕ}

private theorem shiftOrigin_eq_translation (x : Realized c) (a : Space3) (v : x.H.E) :
    shiftOrigin x 1 a v = translation x (0, c.length • a) v := by
  rw [translation_apply, shiftOrigin, one_mul]

/-- The sharp high- and low-sector tests are diagonal under physical translation. -/
theorem selector_shift (D : Labels x j) (a : Space3) (v : x.H.E) :
    D.U (shiftOrigin x 1 a v) = shiftOrigin x 1 a (D.U v) := by
  simp only [shiftOrigin_eq_translation]
  let t := c.length • a
  apply (labelSectors x).ext
  intro m
  change x.F.wave m (D.U (translation x (0,t) v)) =ᵐ[volume]
    x.F.wave m (translation x (0,t) (D.U v))
  filter_upwards [D.selects m (translation x (0,t) v), D.selects m v,
    spatialTranslation_wave t v m, spatialTranslation_wave t (D.U v) m]
    with k hSelect hBase hShift hShiftSelected
  funext s
  rw [hSelect s, hShift, hShiftSelected, Pi.smul_apply, Pi.smul_apply, hBase s]
  split_ifs <;> simp

/-- Rest rotations preserve every mask on the spin entries they can mix. -/
theorem selector_rest (D : Labels x j) (A : Lorentz) (hA : A.L (1,0) = (1,0)) (v : x.H.E) :
    D.U (x.F.boost A v) = x.F.boost A (D.U v) := by
  let R := (vacancyLorentzRotation A hA).val
  apply (labelSectors x).ext
  intro m
  change x.F.wave m (D.U (x.F.boost A v)) =ᵐ[volume] x.F.wave m (x.F.boost A (D.U v))
  have hRot : ∀ᵐ k ∂(volume : Measure (Shell m)),
      x.F.wave m (D.U (x.F.boost A v)) (vacancyShellIsometry R m k) =
        x.F.wave m (x.F.boost A (D.U v)) (vacancyShellIsometry R m k) := by
    filter_upwards [selected_wave_rest D A hA m v, wave_rest_rotated A hA m (D.U v)]
      with k hSel hBoost
    funext s
    exact (congrFun hSel s).trans (hBoost s).symm
  have hBack := (vacancyShellIsometry_measurePreserving R.symm m).quasiMeasurePreserving.ae hRot
  filter_upwards [hBack] with k hk
  have hInv : vacancyShellIsometry R m (vacancyShellIsometry R.symm m k) = k := by
    funext i
    simp only [vacancyShellIsometry_apply, R.apply_symm_apply]
  simpa only [hInv] using hk

/-- Scalar reflection preserves the complete high-shell selector. -/
theorem selector_sign (D : Labels x j) (v : x.H.E) :
    D.U (x.θ.boundary.symmetry.sign v) = x.θ.boundary.symmetry.sign (D.U v) := by
  let T := x.θ.boundary.symmetry
  apply (labelSectors x).ext
  intro m
  change x.F.wave m (D.U (T.sign v)) =ᵐ[volume] x.F.wave m (T.sign (D.U v))
  filter_upwards [D.selects m (T.sign v), D.selects m v, QG.Scalar.Binding.RowSign.wave_sign T m v,
    QG.Scalar.Binding.RowSign.wave_sign T m (D.U v)] with k hSelect hBase hSign hSignSelected
  funext s
  rw [hSelect s, hSign s, hSignSelected s, hBase s]
  split_ifs <;> simp

/-- Conjugate reflection preserves the complete high-shell selector. -/
theorem selector_mate (D : Labels x j) (v : x.H.E) :
    D.U (x.θ.boundary.symmetry.mate v) = x.θ.boundary.symmetry.mate (D.U v) :=
  frameSelection_mate D v

theorem shift_sign (x : Realized c) (a : Space3) (v : x.H.E) :
    shiftOrigin x 1 a (x.θ.boundary.symmetry.sign v) =
      x.θ.boundary.symmetry.sign (shiftOrigin x 1 a v) := by
  simp only [shiftOrigin_eq_translation]
  exact translation_sign (c.length • a) v

theorem shift_mate (x : Realized c) (a : Space3) (v : x.H.E) :
    shiftOrigin x 1 a (x.θ.boundary.symmetry.mate v) =
      x.θ.boundary.symmetry.mate (shiftOrigin x 1 a v) := by
  simp only [shiftOrigin_eq_translation]
  exact translation_mate (c.length • a) v

end QG.Scalar.Measurements.Laboratory
