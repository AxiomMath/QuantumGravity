import QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingAttachmentRotation
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingReserveInstall

/-! The physical moving-reserve projection is invariant under proper rest rotations. -/

noncomputable section

open Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct

namespace QG.Scalar.Binding.MovingReserveRotation

open MovingRowSet
open MovingDigitSupply (digits_pos)
open private inverse_boost from QG.Scalar.BlackHoles.Binding.Vacancies.BindingFixedRotation
open private vacancyInverse_rest from QG.Scalar.BlackHoles.Binding.Vacancies.VacancyInsertRotation

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b}
  {C τ : ℝ} {first : ℕ} (S : Supply p first C τ)

theorem range_rotation (a : Cell) (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    MapsTo (x.F.boost A) (range (attachment x S a)) (range (attachment x S a)) := by
  unfold attachment
  by_cases h : first ≤ a.scaleIndex ∧ a.band.Nonempty
  · rw [dite_eq_left h]
    let a' : MovingFillingFamilies.ActiveCell a.scaleIndex := ⟨a, rfl, h.2⟩
    let F := S.family a.scaleIndex h.1
    let margin := S.margin a h.1
    let ordered := MovingPhysicalBlocks.raw_blocks (first := first) x F a' (digits_pos _) margin
      (S.start.trans h.1)
    exact MovingAttachmentRotation.attach_mapsTo x F a' (digits_pos _) margin A hA ordered
  · rw [dite_eq_right h]
    rintro _ ⟨u, rfl⟩
    exact ⟨u, (map_zero (x.F.boost A)).symm⟩

/-- The rotation and its inverse preserve every cell range, including
the zero ranges, so the projection onto their closed sum commutes. -/
theorem commutes (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    Commute (MovingReserveSum.projection (attachment x S)) (unitaryOp (x.F.boost A)) := by
  let T := unitaryOp (x.F.boost A)
  change Commute _ T
  apply MovingReserveSum.commutes (attachment x S) T
  · intro a u
    obtain ⟨v, hv⟩ := range_rotation x S a A hA (mem_range_self u)
    exact ⟨a, v, hv.symm⟩
  · intro a u
    obtain ⟨v, hv⟩ := range_rotation x S a (QG.Boson.inverseBoost A) (vacancyInverse_rest A hA)
      (mem_range_self u)
    refine ⟨a, v, ?_⟩
    change (unitaryOp (x.F.boost A)).adjoint (attachment x S a u) = attachment x S a v
    have hAdj : (unitaryOp (x.F.boost A)).adjoint = unitaryOp (x.F.boost A).symm :=
      (x.F.boost A).adjoint_eq_symm
    rw [hAdj]
    change (x.F.boost A).symm (attachment x S a u) = attachment x S a v
    rw [inverse_boost]
    exact hv.symm

end QG.Scalar.Binding.MovingReserveRotation
