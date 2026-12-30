import QG.Scalar.Laboratory.Communication.Controllers.FibreEscape
import QG.Scalar.Measurements.Laboratory.SwapWindows
import QG.Scalar.Scattering.Transport.FieldCutLevels
import QG.Scalar.Scattering.Transport.FieldCutLocal

/-! Every bounded energy interval sees only finitely many dyads.
This gives the escape test for the closed sum of all source projections. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Measurements.Laboratory.ElementaryPlan

open ScalarModel ScalarModel.Lab Boson Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false

theorem source_escape {c : Constants} {P Q : ℕ → JointPrice}
    (Y : ElementaryPlan c P Q) :
    FieldCutAction (base c) (fieldCutLevelSum Y.cut) := by
  apply FieldCutAction.of_energy
  intro L
  obtain ⟨_, _, bound⟩ := energy_window_price c
  obtain ⟨_, I, _, above⟩ := bound (L + 1) (by simp)
  let E : Spectrum completedHilbert := (base c).F.energy
  let cut := E.P (Iic (L : ℝ))
  have hZero (j : ℕ) (hj : j ∉ I) (v : completedHilbert.E) : cut (Y.cut j v) = 0 := by
    by_cases hy : Y.start ≤ j
    · let D := Icc (c.mass * baseMass j / 2) (2*c.mass*baseMass j)
      have hLow : (L : ℝ) < c.mass * baseMass j / 2 := by simpa using above j hj
      have he : Iic (L : ℝ) ∩ D = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun _ h => hLow.not_ge (h.2.1.trans h.1)
      have hw : E.P D (Y.cut j v) = Y.cut j v :=
        projection_energyWindow _ _ (Y.ready _ hy).1.1 _ _ (Y.tests hy).1 v
      have h := DFunLike.congr_fun (E.inter (Iic (L : ℝ)) D measurableSet_Iic measurableSet_Icc).symm
        (Y.cut j v)
      rw [mul_apply_eq_comp, hw, he] at h
      exact h.trans ((Recognition.lawZero E MeasurableSet.empty _).mp measure_empty)
    · rw [show Y.cut j = 0 from dite_eq_right hy, zero_apply, map_zero]
  have hFinite : FieldCutAction (base c) (∑ j ∈ I, Y.cut j) := by
    apply FieldCutAction.sum
    intro j _
    by_cases hy : Y.start ≤ j
    · exact projection_escape (Y.tests hy).1
    · rw [show Y.cut j = 0 from dite_eq_right hy]
      exact fun _ _ => FieldCutSequence.zero
  intro v hv
  refine (show (fun n => cut (fieldCutLevelSum Y.cut (v n))) =
      (fun n => cut ((∑ j ∈ I, Y.cut j) (v n))) from ?_) ▸
    (hFinite v hv).energyCut measurableSet_Iic
  funext n
  erw [sum_apply, map_sum]
  exact ((fieldCutLevelSum_hasSum Y.cut Y.project (fun _ _ h => Y.disjoint _ _ h)
    (v n)).mapL cut).unique (hasSum_sum_of_ne_finset_zero fun j hj => hZero j hj (v n))

end QG.Scalar.Measurements.Laboratory.ElementaryPlan
