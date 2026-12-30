import QG.Scalar.Laboratory.Communication.Controllers.FrameMate
import QG.Scalar.Laboratory.Communication.Controllers.InteractionSign
import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate

/-! The full labelled interaction preserves the physical mate if the low dial does. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson
open QG.Scalar.Laboratory.LabTriangle (triangle)
open private labelSectors from QG.Scalar.Laboratory.Controls.LabFrameSynthesis
open private frameNeg_measurePreserving from QG.Scalar.Laboratory.Communication.Controllers.FrameMate
open private translation from QG.Scalar.Laboratory.Dials.LabTriangleMoved
open private spatialTranslation_wave dialAt_commutes interaction_inner_dialAt
  from QG.Scalar.Laboratory.Communication.Controllers.InteractionSign

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {j : ℕ}

private theorem spatialCharacter_mate (a : Space3) {n : ℕ} (k : Shell n) :
    conj (character c.hbar (0,a) (freeTotal c.hbar (-k))) =
      character c.hbar (0,a) (freeTotal c.hbar k) := by
  have hMomentum : (freeTotal c.hbar (-k)).2 = -(freeTotal c.hbar k).2 := by
    simp only [freeTotal_space, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]
  simp only [character, hMomentum, zero_mul, zero_sub, inner_neg_right, neg_neg, neg_div,
    Complex.ofReal_neg, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
    neg_mul, mul_neg]

private theorem translation_mate (a : Space3) :
    Function.Commute (translation x (0,a)) x.θ.boundary.symmetry.mate := by
  intro v
  let T := x.θ.boundary.symmetry
  apply (labelSectors x).ext
  intro n
  change x.F.wave n (translation x (0,a) (T.mate v)) =ᵐ[volume]
    x.F.wave n (T.mate (translation x (0,a) v))
  filter_upwards [spatialTranslation_wave a (T.mate v) n,
    (frameNeg_measurePreserving n).quasiMeasurePreserving.ae (spatialTranslation_wave a v n),
    QG.Scalar.Binding.vacancyFock_wave_mate x.F T v n, QG.Scalar.Binding.vacancyFock_wave_mate x.F T (translation x (0,a) v) n]
    with k hLeft hRight hMate hMateMoved
  have hReflect : x.F.wave n (translation x (0,a) v) (-k) =
      character c.hbar (0,a) (freeTotal c.hbar (-k)) • x.F.wave n v (-k) := hRight
  funext i
  rw [hLeft, Pi.smul_apply, congrFun hMate i, congrFun hMateMoved i]
  simp only [mateSector, hReflect, Pi.smul_apply, smul_eq_mul, map_mul, spatialCharacter_mate]

/-- Conjugate reflection of the low dial lifts through the pointwise frame read. -/
theorem interaction_mate (D : Labels x j) (hj : 2 ≤ j) (d : Op x.H)
    (hd : ∀ v, d (x.θ.boundary.symmetry.mate v) = x.θ.boundary.symmetry.mate (d v))
    (v : x.H.E) : interaction D hj d (x.θ.boundary.symmetry.mate v) =
      x.θ.boundary.symmetry.mate (interaction D hj d v) := by
  let T := x.θ.boundary.symmetry
  have hReal (r : ℝ) (u : x.H.E) : T.mate ((r : ℂ) • u) = (r : ℂ) • T.mate u := by
    change QG.Scalar.Binding.RowMate.mateOp T ((r : ℂ) • u) = (r : ℂ) • QG.Scalar.Binding.RowMate.mateOp T u
    rw [map_smulₛₗ, Complex.conj_ofReal]
  have hDial (X : Forty) : Function.Commute (dialAt x j d X) T.mate := by
    apply dialAt_commutes _ _ _ _ hd hReal
    intro u
    change translation x (0, (physicalS j * c.length) • X 0)
        (x.F.boost (triangle.pose X) (T.mate u)) =
      T.mate (translation x (0, (physicalS j * c.length) • X 0)
        (x.F.boost (triangle.pose X) u))
    rw [(QG.Scalar.Binding.BindingSourceMate.rotation x _ (triangle.stationary X) u).symm, translation_mate _ _]
  apply ext_inner_left ℂ
  intro w
  suffices h : ∀ u, ⟪T.mate u, interaction D hj d (T.mate v)⟫_ℂ =
      ⟪T.mate u, T.mate (interaction D hj d v)⟫_ℂ by
    have hInv : T.mate (T.mate w) = w := T.involutive w
    simpa only [hInv] using h (T.mate w)
  intro u
  rw [T.anti, interaction_inner_dialAt, interaction_inner_dialAt, ← integral_conj]
  apply integral_congr_ae
  exact ae_of_all _ fun X => by
    change ⟪D.atFrame (T.mate u) X, dialAt x j d X (D.atFrame (T.mate v) X)⟫_ℂ =
      conj ⟪D.atFrame u X, dialAt x j d X (D.atFrame v X)⟫_ℂ
    rw [atFrame_mate D u X, atFrame_mate D v X, hDial X _, T.anti]

end QG.Scalar.Measurements.Laboratory
