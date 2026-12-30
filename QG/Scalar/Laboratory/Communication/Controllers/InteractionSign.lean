import QG.Scalar.Laboratory.Communication.Controllers.FrameSign
import QG.Scalar.Laboratory.Communication.Controllers.Interaction
import QG.Scalar.Scattering.Products.PoleSingleTest

/-! The full labelled interaction preserves scalar sign if the low dial does. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition
open QG.Scalar.Laboratory.LabTriangle (triangle)
open private labelSectors from QG.Scalar.Laboratory.Controls.LabFrameSynthesis
open private translation translation_apply movedUnitary from QG.Scalar.Laboratory.Dials.LabTriangleMoved
open private dialAt_apply from QG.Scalar.Laboratory.Communication.Controllers.Interaction
open private Scattering.fock_charge_bounded_wave from QG.Scalar.Scattering.Products.PoleSingleTest

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j : ℕ}

private theorem spatialTranslation_wave (a : Space3) (v : x.H.E) (n : ℕ) :
    ∀ᵐ k ∂volume, x.F.wave n (translation x (0,a) v) k =
      character c.hbar (0,a) (freeTotal c.hbar k) • x.F.wave n v k := by
  rw [translation_apply]
  exact Scattering.fock_charge_bounded_wave x.F (charBB c.hbar (0,a)) v n

private theorem translation_sign (a : Space3) :
    Function.Commute (translation x (0,a)) x.θ.boundary.symmetry.sign := by
  intro v
  let T := x.θ.boundary.symmetry
  apply (labelSectors x).ext
  intro n
  change x.F.wave n (translation x (0,a) (T.sign v)) =ᵐ[volume]
    x.F.wave n (T.sign (translation x (0,a) v))
  filter_upwards [spatialTranslation_wave a (T.sign v) n, spatialTranslation_wave a v n,
    QG.Scalar.Binding.RowSign.wave_sign T n v, QG.Scalar.Binding.RowSign.wave_sign T n (translation x (0,a) v)]
    with k hLeft hRight hSign hSignMoved
  funext i
  rw [hLeft, Pi.smul_apply, hSign i, hSignMoved i, hRight, Pi.smul_apply]
  simp only [smul_eq_mul]
  ring

private theorem dialAt_commutes (d : Op x.H) (X : Forty) (M : x.H.E → x.H.E)
    (hMove : Function.Commute (movedUnitary x (physicalS j) X) M)
    (hDial : Function.Commute d M)
    (hSmul : ∀ (r : ℝ) (u : x.H.E), M ((r : ℂ) • u) = (r : ℂ) • M u) :
    Function.Commute (dialAt x j d X) M := by
  let U := movedUnitary x (physicalS j) X
  intro v
  have hInv : U.symm (M v) = M (U.symm v) := by
    apply U.injective
    rw [U.apply_symm_apply, hMove (U.symm v), U.apply_symm_apply]
  rw [dialAt_apply, dialAt_apply, hInv, hDial _, hMove _, hSmul]

private theorem interaction_inner_dialAt (D : Labels x j) (hj : 2 ≤ j) (d : Op x.H)
    (u v : x.H.E) : ⟪u, interaction D hj d v⟫_ℂ =
      ∫ X : Forty, ⟪D.atFrame u X, dialAt x j d X (D.atFrame v X)⟫_ℂ := by
  simpa only [dialAt, smul_apply, inner_smul_right] using ((interaction_shifted D hj d).2 u v).2

/-- Scalar parity of the low dial lifts through the forty labelled legs. -/
theorem interaction_sign (D : Labels x j) (hj : 2 ≤ j) (d : Op x.H)
    (hd : ∀ v, d (x.θ.boundary.symmetry.sign v) = x.θ.boundary.symmetry.sign (d v))
    (v : x.H.E) : interaction D hj d (x.θ.boundary.symmetry.sign v) =
      x.θ.boundary.symmetry.sign (interaction D hj d v) := by
  let T := x.θ.boundary.symmetry
  have hDial (X : Forty) : Function.Commute (dialAt x j d X) T.sign := by
    apply dialAt_commutes _ _ _ _ hd (fun r z => map_smul T.sign (r : ℂ) z)
    intro u
    change translation x (0, (physicalS j * c.length) • X 0)
        (x.F.boost (triangle.pose X) (T.sign u)) =
      T.sign (translation x (0, (physicalS j * c.length) • X 0)
        (x.F.boost (triangle.pose X) u))
    have hRotation : x.F.boost (triangle.pose X) (T.sign u) =
        T.sign (x.F.boost (triangle.pose X) u) :=
      DFunLike.congr_fun (QG.Scalar.Binding.RowSign.rotation_sign (x := x) _ (triangle.stationary X)).eq u
    rw [hRotation, translation_sign _ _]
  apply ext_inner_left ℂ
  intro u
  obtain ⟨u, rfl⟩ := T.sign.surjective u
  change ⟪T.sign u, interaction D hj d (T.sign v)⟫_ℂ =
    ⟪T.sign u, T.sign (interaction D hj d v)⟫_ℂ
  rw [T.sign.inner_map_map, interaction_inner_dialAt, interaction_inner_dialAt]
  apply integral_congr_ae
  exact ae_of_all _ fun X => by
    change ⟪D.atFrame (T.sign u) X, dialAt x j d X (D.atFrame (T.sign v) X)⟫_ℂ =
      ⟪D.atFrame u X, dialAt x j d X (D.atFrame v X)⟫_ℂ
    rw [atFrame_sign D u X, atFrame_sign D v X, hDial X _, T.sign.inner_map_map]

end QG.Scalar.Measurements.Laboratory
