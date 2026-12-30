import QG.Scalar.Laboratory.Controls.ScreenedPilot

/-! Screen witnesses for the three-preset library. -/

noncomputable section

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Lab QG.Canonical.CellPatterns

theorem triplePatternLibrary_pilotFiducial_screen (i : Fin 3) :
    Screen fiducialScreen (triplePatternLibrary.pattern (triplePatternLibrary.pilot i 0)).1 := by
  induction i using Fin.addCases (m := 2) (n := 1) with
  | left i =>
    rw [triplePatternLibrary_pilotOld]
    exact dualPatternLibrary_pilotFiducial_screen i
  | right i =>
    rw [triplePatternLibrary_pilotFiducial]
    simpa only [triplePilotStencil, Fin.addCases_right, thirdRigidStencil] using thirdRigidFiducial_screen

theorem triplePatternLibrary_pilotHead_screen (i : Fin 3) (j : Fin 10)
    (hj : j = 0 ∨ 7 ≤ j.val) :
    let z := triplePatternLibrary.pattern (triplePatternLibrary.pilot i j)
    z.2 = 0 ∧ ∃ C : Mat3, C.IsSymm ∧ Screen C z.1 := by
  rcases hj with rfl | hj
  · exact ⟨congrArg Prod.snd (triplePatternLibrary_pilotFiducial i),
      fiducialScreen, fiducialScreen_symm, triplePatternLibrary_pilotFiducial_screen i⟩
  · let k : Fin 3 := ⟨j.val - 7, by omega⟩
    have hk : k.natAdd 7 = j := by
      apply Fin.ext
      change 7 + (j.val - 7) = j.val
      omega
    rw [← hk]
    exact ⟨(triplePatternLibrary_pilotAuxiliary_screen i k).1, screenForm false,
      screenForm_symm false, (triplePatternLibrary_pilotAuxiliary_screen i k).2⟩

/-- Every marked head of every installed triple-library pilot meets the
frozen laboratory shape clause. -/
theorem triplePatternLibrary_pilotAt_headShape {ι : Type} {F : ι → Slice}
    {P : Pilot ι} {p : Space3} {d : ℝ}
    (h : triplePatternLibrary.pilotAt F P p d) :
    ∀ k ∈ heads P, RailShape (F k) true p d := by
  obtain ⟨i, hi⟩ := h
  rintro k ⟨j, hj, rfl⟩
  obtain ⟨hScalar, C, hSymm, hScreen⟩ := triplePatternLibrary_pilotHead_screen i j hj
  exact dilated_tensorRailShape (hi j)
    (triplePatternLibrary.compact (triplePatternLibrary.pilot i j)) hScalar hSymm hScreen

end QG.Scalar.Laboratory
