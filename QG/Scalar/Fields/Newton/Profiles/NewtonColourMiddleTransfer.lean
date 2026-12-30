import QG.Scalar.Integration.LocalTests.RegisteredMiddleRows

/-! Stability of the count-local middle row under a sandwiched raw-row error. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Scattering
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_count middle_energy middle_project)
open Scattering.RadialRegistration (base)

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- A uniform raw-row error between energy cuts increases the middle-row norm
bound by the same amount on each finite input count. -/
theorem newton_colour_middle_transfer (c : Constants) (visible : ℕ) (stage : ℕ → ℕ) (j : ℕ)
    (K A G : ℕ → ℕ → Op completedHilbert) (X : Op completedHilbert)
    (hX : ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      middleRow c visible stage K A j n v = X v) {L : ℝ} (hL : 0 ≤ L) :
    let Q : Op completedHilbert := (base c).F.energy.P (Iic (c.mass * (16 * r j)))
    (∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      ‖(Q * G n j * Q - Q * A n j * Q) v‖ ≤ L * ‖v‖) →
    ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      ‖middleRow c visible stage K G j n v‖ ≤ (L + ‖X‖) * ‖v‖ := by
  intro Q hdiff n v hv
  let M := middle c visible stage j
  let D := Q * G n j * Q - Q * A n j * Q
  let S := visibleSum c visible stage K (Finset.Icc (j - 7) (j + 4)) n
  have hProject := middle_project c visible stage j
  have hStar : IsStarProjection M := ⟨hProject.2, hProject.1⟩
  have hContract (u : completedHilbert.E) : ‖M u‖ ≤ ‖u‖ :=
    (M.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg _) (hStar.norm_le _))
  have hQOn (u : completedHilbert.E) : Q (M u) = M u :=
    middle_energy c visible stage j u
  have hMOn (u : completedHilbert.E) : M (Q u) = M u := by
    have hRight : Q * M = M := ContinuousLinearMap.ext hQOn
    have hMSelf : IsSelfAdjoint M := hProject.1
    have hQSelf : IsSelfAdjoint Q := (base c).F.energy.symm _ measurableSet_Iic
    have hLeft : M * Q = M := by
      simpa only [star_mul, hMSelf.star_eq, hQSelf.star_eq] using congrArg star hRight
    exact congrArg (fun T : Op completedHilbert => T u) hLeft
  have hw : finiteCount (base c) n (M v) := middle_count c visible stage j hv
  have hError : ‖M (D (M v))‖ ≤ L * ‖v‖ :=
    (hContract _).trans ((hdiff n (M v) hw).trans
      (mul_le_mul_of_nonneg_left (hContract v) hL))
  have hRead : middleRow c visible stage K G j n v = X v + M (D (M v)) := by
    rw [← hX n v hv]
    change M ((G n j - S) (M v)) = M ((A n j - S) (M v)) + M (D (M v))
    simp only [D, mul_apply_eq_comp, sub_apply, map_sub, hQOn, hMOn]
    abel
  rw [hRead]
  calc
    _ ≤ ‖X v‖ + ‖M (D (M v))‖ := norm_add_le _ _
    _ ≤ ‖X‖ * ‖v‖ + L * ‖v‖ := add_le_add (X.le_opNorm v) hError
    _ = _ := by ring

end QG.Scalar.Fields
