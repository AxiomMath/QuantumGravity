import QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight
import QG.Canonical.BlackHoles.SpatialInput
import QG.Spectral.Translations

/-! The centre translation has the same sign on the two clock
summands, since the physical reversal negates momentum and conjugates. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel Boson Recognition
open Canonical.SpatialInput (translate)
open private wave_bounded from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingShortFlight
open private shell_neg_measurePreserving from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceMate

set_option autoImplicit false

variable {c : Constants}

private theorem character_reverse (Y : Space3) {n : ℕ} (k : Shell n) :
    conj (character c.hbar (0, c.length • Y) (freeTotal c.hbar (-k))) =
      character c.hbar (0, c.length • Y) (freeTotal c.hbar k) := by
  simp only [character, zero_mul, zero_sub, freeTotal_space, Pi.neg_apply, smul_neg,
    Finset.sum_neg_distrib, inner_neg_right, neg_neg, neg_div, Complex.ofReal_neg,
    ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, mul_neg]

/-- The physical action on the unplaced and placed vectors uses the
translation length in the same units as the centre read. -/
theorem lineTranslate_mate (x : Realized c) (Y : Space3) :
    Function.Commute x.θ.boundary.symmetry.mate (translate x Y) := by
  let T := x.θ.boundary.symmetry
  let S : Sectors x.H := ⟨x.F.wave, x.F.valid, x.F.inner, x.F.full⟩
  intro v
  apply S.ext
  intro n
  have hw := wave_bounded x (charBB c.hbar (0, c.length • Y)) n
  filter_upwards [QG.Scalar.Binding.vacancyFock_wave_mate x.F T (translate x Y v) n,
    QG.Scalar.Binding.vacancyFock_wave_mate x.F T v n, hw (T.mate v),
    (shell_neg_measurePreserving n).quasiMeasurePreserving.ae (hw v)] with k h₁ h₂ h₃ h₄
  change x.F.wave n (T.mate (translate x Y v)) k =
    x.F.wave n (x.F.charge.bounded _ (T.mate v)) k
  rw [h₁, h₃, h₂]
  funext i
  change conj (x.F.wave n (x.F.charge.bounded _ v) (-k) i) = _
  rw [h₄, Pi.smul_apply, smul_eq_mul, map_mul, character_reverse]
  rfl

end QG.Scalar.Integration.RegisteredClockBlocks
