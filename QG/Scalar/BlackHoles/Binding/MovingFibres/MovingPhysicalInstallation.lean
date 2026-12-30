import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHead
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingHeadGraph
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalLevels

/-! Install the actual old and late physical chains using a surjective
isometry between each pair of full head ranges. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BindingRanges

namespace QG.Scalar.Binding.MovingPhysicalInstallation

open MovingPhysicalLevels (Heads HeadVacancyOrthogonal levels)
open MovingVacancyGeometry (oldStrip lateStrip)
open private space from QG.Scalar.BlackHoles.Binding.Vacancies.Shift

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}
  {P Q : ℕ → Op x.H} {lower : ℕ → ℝ}

/-- The closed physical source projections and the actual old-to-late
transfers. The image is the orthogonal sum of all the old heads. -/
structure Data (p : Body.Calibration b) (P Q : ℕ → Op x.H) (lower : ℕ → ℝ) where
  oldHeads : Heads x P
  lateHeads : Heads x Q
  oldApart : HeadVacancyOrthogonal p .old lower P
  lateApart : HeadVacancyOrthogonal p .late lower Q
  block : ∀ j, (P j).range ≃ₗᵢ[ℂ] (Q j).range
  image : Op x.H
  imageProject : IsStarProjection image
  imageSum : ∀ v, HasSum (fun j => P j v) (image v)

namespace Data

variable (D : Data p P Q lower)

abbrev old : ShiftLevels x.H ℕ :=
  levels p .old lower D.oldHeads D.oldApart

abbrev late : ShiftLevels x.H ℕ :=
  levels p .late lower D.lateHeads D.lateApart

private theorem old_eq (j : ℕ) : D.old.level 0 j = P j :=
  MovingPhysicalLevels.head_eq p .old lower D.oldHeads D.oldApart j

private theorem late_eq (j : ℕ) : D.late.level 0 j = Q j :=
  MovingPhysicalLevels.head_eq p .late lower D.lateHeads D.lateApart j

private def transfer : MovingHead.Transfer D.old D.late := fun j =>
  let xOld : MovingHead.source D.old j = (P j).range := congrArg (fun a : Op x.H => a.range) (D.old_eq j)
  let xLate : MovingHead.source D.late j = (Q j).range := congrArg (fun a : Op x.H => a.range) (D.late_eq j)
  ((LinearIsometryEquiv.ofEq _ _ xOld).trans (D.block j)).trans
    (LinearIsometryEquiv.ofEq _ _ xLate.symm)

/-- The physical completion on the whole boundary Hilbert space. -/
def completion : MovingCompletion.Data x.H :=
  MovingHead.completion D.old D.late D.transfer D.image D.imageProject fun v => by
    simpa only [old_eq] using D.imageSum v

theorem unitary_fixes_lowNumber (v : x.H.E) :
    let w := BindingChainAssembly.lowNumber x v
    MovingCompletion.unitary D.completion w = w ∧
      (MovingCompletion.unitary D.completion).symm w = w := by
  dsimp only
  have hf := MovingCompletion.fixes_outside (v := BindingChainAssembly.lowNumber x v) D.completion
    (fun k j => MovingPhysicalLevels.level_lowNumber_eq_zero p .old lower D.oldHeads D.oldApart k j v)
    (fun k j => MovingPhysicalLevels.level_lowNumber_eq_zero p .late lower D.lateHeads D.lateApart k j v)
  exact ⟨hf, (MovingCompletion.unitary D.completion).symm_apply_eq.mpr hf.symm⟩

variable {f : Factors x} {M : Body.Assignment f p}

/-- The physical heads discharge the shift inputs to the frozen moving
installation. The defect read, assignment compatibility and equality with
the selected occupied factor remain at the same physical data. -/
def installation (installed : MovingCompletion.unitary D.completion = f.occupied)
    (disjointFixed : M.fixed * D.image = 0)
    (good : M.P true * D.image = M.moving * D.image)
    (price : ∃ C > (0 : ℝ), ∀ j,
      |lower j - MovingVacancyGeometry.defectReference p j| ≤ C)
    (defect : ∀ j v, (MovingVacancyBanks.bank x (oldStrip p) lateStrip lower
      (.defect j)).reads ((1 - M.moving) (f.occupied.symm (Q j v)))) :
    MovingInstallation.Inputs (M := M) (Q := Q) D.completion where
  installed := installed
  lateHead := funext D.late_eq
  oldActions := MovingPhysicalLevels.physicalIntertwining p .old lower D.oldHeads D.oldApart
  lateActions := MovingPhysicalLevels.physicalIntertwining p .late lower D.lateHeads D.lateApart
  disjointFixed := disjointFixed
  good := good
  lower := lower
  price := price
  oldStrip := oldStrip p
  lateStrip := lateStrip
  weights := MovingVacancyGeometry.weights p
  oldWave := MovingPhysicalLevels.reads p .old lower D.oldHeads D.oldApart
  lateWave := MovingPhysicalLevels.reads p .late lower D.lateHeads D.lateApart
  oldDefect := defect

end Data

end QG.Scalar.Binding.MovingPhysicalInstallation
