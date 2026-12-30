import QG.Scalar.Laboratory.Dials.LabTriangleMoved
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

/-! Covariance of the installed moved operators under changes of position and pose. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Recognition QG.Scalar.Laboratory.LabTriangle
open QG.Scalar.Binding (vacancyLorentzRotation vacancyLorentzRotation_apply vacancyShellIsometry
  vacancyShellIsometry_apply)
open private sectors boost_eq from QG.Scalar.Laboratory.Dials.LabTriangleMoved

set_option autoImplicit false

variable {c : Constants}

private theorem charge_bounded_eq_sectors (x : Realized c) {f : Four → ℂ}
    (hf : IsBoundedBorel f) (v : x.H.E) :
    x.F.charge.bounded f v = ((sectors x.F).fock c.hbar).charge.bounded f v := by
  let F := (sectors x.F).fock c.hbar
  have hP (E : Set Four) (hE : MeasurableSet E) (u : x.H.E) :
      x.F.charge.P E u = F.charge.P E u := by
    apply (sectors x.F).ext
    intro n
    filter_upwards [x.F.particles E hE n u, F.particles E hE n u] with k hk hF
    exact hk.trans hF.symm
  have hLaw (u : x.H.E) : x.F.charge.law u = F.charge.law u := by
    let := x.F.charge.finite u
    let := F.charge.finite u
    apply Measure.ext
    intro E hE
    rw [← ENNReal.ofReal_toReal (measure_ne_top (x.F.charge.law u) E),
      ← ENNReal.ofReal_toReal (measure_ne_top (F.charge.law u) E),
      ← measureReal_def, ← measureReal_def, x.F.charge.mass u E hE, F.charge.mass u E hE, hP E hE u]
  have hEq : x.F.charge.bounded f = F.charge.bounded f := by
    apply operatorDiag
    intro u
    rw [boundedDiag _ hf u, boundedDiag _ hf u, hLaw u]
  exact DFunLike.congr_fun hEq v

private theorem boost_character (x : Realized c) (A : Lorentz) (b : Four) (v : x.H.E) :
    x.F.boost A (x.F.charge.bounded (character c.hbar b) v) =
      x.F.charge.bounded (character c.hbar (A.L b)) (x.F.boost A v) := by
  rw [charge_bounded_eq_sectors x (charBB c.hbar b),
    charge_bounded_eq_sectors x (charBB c.hbar (A.L b))]
  simp only [boost_eq]
  exact (sectors x.F).boost_translates c.quantum A b v

/-- Translating all the positions adds the same translation to the moved operator. -/
theorem moved_shift (x : Realized c) (S : ℝ) (X : Forty) (a : Space3)
    (hPose : triangle.pose (X + fun _ => a) = triangle.pose X) (v : x.H.E) :
    moved x triangle S (X + fun _ => a) v = shiftOrigin x S a (moved x triangle S X v) := by
  let Y : Forty := X + fun _ => a
  let b : Four := (0, (S * c.length) • a)
  let d : Four := (0, (S * c.length) • X 0)
  have hShift : (0, (S * c.length) • Y 0) = b + d := by
    change ((0, (S * c.length) • (X 0 + a)) : Four) = (0 + 0, (S * c.length) • a + (S * c.length) • X 0)
    rw [smul_add, add_comm ((S * c.length) • X 0), zero_add]
  change x.F.charge.bounded (character c.hbar (0, (S * c.length) • Y 0))
      (x.F.boost (triangle.pose Y) v) =
    x.F.charge.bounded (character c.hbar b)
      (x.F.charge.bounded (character c.hbar d) (x.F.boost (triangle.pose X) v))
  have hPose' : triangle.pose Y = triangle.pose X := hPose
  rw [hPose', hShift, charAdd]
  exact (boundedMul x.F.charge (charBB c.hbar b) (charBB c.hbar d) (x.F.boost (triangle.pose X) v)).symm

/-- A rest rotation of the positions and pose acts on the moved output by the same boost. -/
theorem moved_rest (x : Realized c) (S : ℝ) (A : Lorentz) (hA : A.L (1, 0) = (1, 0))
    (X : Forty) (hPose : triangle.pose (vacancyShellIsometry (vacancyLorentzRotation A hA).val 40 X) =
      composeBoost A (triangle.pose X)) (v : x.H.E) :
    moved x triangle S (vacancyShellIsometry (vacancyLorentzRotation A hA).val 40 X) v =
      x.F.boost A (moved x triangle S X v) := by
  let R := (vacancyLorentzRotation A hA).val
  let Y := vacancyShellIsometry R 40 X
  let b : Four := (0, (S * c.length) • X 0)
  have hOrigin : A.L b = (0, (S * c.length) • Y 0) := by
    simp only [b, vacancyLorentzRotation_apply A hA, Y, vacancyShellIsometry_apply, R, map_smul]
  change x.F.charge.bounded (character c.hbar (0, (S * c.length) • Y 0))
      (x.F.boost (triangle.pose Y) v) =
    x.F.boost A (x.F.charge.bounded (character c.hbar b) (x.F.boost (triangle.pose X) v))
  have hPose' : triangle.pose Y = composeBoost A (triangle.pose X) := hPose
  rw [boost_character, hOrigin, hPose']
  simp only [boost_eq, Sectors.boost_compose]

end QG.Scalar.Measurements.Laboratory
