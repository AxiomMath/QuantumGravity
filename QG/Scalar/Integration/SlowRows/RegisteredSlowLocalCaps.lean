import QG.Scalar.Integration.SlowRows.RegisteredSlowMiddleCount

/-! Comparing the local occupation cuts of the slow contact ladders. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Recognition Oscillator Fields
open private wickOccupation_total wickOccupationCut wickOccupationCut_apply wickOccupationCut_adjoint
  from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator

set_option autoImplicit false

variable {H : Hilbert} {d : ℕ}

/-- A larger creator cap agrees with the local cap on the local-count range. -/
private theorem slowLocal_creator_comp_cut (T : Columns H (Occupation d))
    {M R : ℕ} (hMR : M ≤ R) (i : Fin d) :
    (relativeEntry_countMiddle T R i (fun _ => 1)).comp (wickOccupationCut T M) =
      relativeEntry_countMiddle T M i (fun _ => 1) := by
  apply onTotal (wickOccupation_total T)
  rintro ⟨a,w⟩
  simp only [ContinuousLinearMap.comp_apply, wickOccupationCut_apply]
  by_cases h : level a ≤ M
  · rw [ite_eq_left h, relativeEntry_countMiddle_apply, ite_eq_left (h.trans hMR),
      relativeEntry_countMiddle_apply, ite_eq_left h]
  · rw [ite_eq_right h, map_zero, relativeEntry_countMiddle_apply, ite_eq_right h]

/-- The larger removal cap has the same result on the local-count range. -/
private theorem slowLocal_remove_comp_cut (T : Columns H (Occupation d))
    {M R : ℕ} (hMR : M ≤ R) (i : Fin d) :
    (relativeEntry_countMiddle T R i (fun _ => 1)).adjoint.comp (wickOccupationCut T M) =
      (relativeEntry_countMiddle T M i (fun _ => 1)).adjoint.comp (wickOccupationCut T M) := by
  let K := wickOccupationCut T M
  have hComp :
      K.comp (relativeEntry_countMiddle T R i (fun _ => 1)) =
        K.comp (relativeEntry_countMiddle T M i (fun _ => 1)) := by
    apply onTotal (wickOccupation_total T)
    rintro ⟨a,w⟩
    simp only [ContinuousLinearMap.comp_apply, relativeEntry_countMiddle_apply]
    by_cases ha : level a ≤ M
    · rw [ite_eq_left ha, ite_eq_left (ha.trans hMR)]
    · rw [ite_eq_right ha, map_zero]
      by_cases hR : level a ≤ R
      · have ha' : ¬level (a + step i) ≤ M := by
          rw [level_add_step]
          omega
        rw [ite_eq_left hR, map_smul]
        rw [show K (T.V (a + step i) w) = 0 by
          dsimp only [K]
          rw [wickOccupationCut_apply, ite_eq_right ha'], smul_zero]
      · rw [ite_eq_right hR, map_zero]
  have h := congrArg ContinuousLinearMap.adjoint hComp
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    show K.adjoint = K from wickOccupationCut_adjoint T M] at h
  exact h

/-- The output of the corrected middle has local occupation at most `M+2`. -/
private theorem slowLocal_cut_comp_middle (T : Columns H (Occupation d))
    (k M : ℕ) (q j l : Fin d) :
    (wickOccupationCut T (M+2)).comp (slowMiddle T k M q j l) = slowMiddle T k M q j l := by
  apply onTotal (wickOccupation_total T)
  rintro ⟨a,w⟩
  simp only [ContinuousLinearMap.comp_apply, slowMiddle_apply]
  by_cases ha : level a + 1 ≤ M
  · have hCount : level (a + step q + step l + step j) ≤ M + 2 := by
      simp only [level_add_step]
      omega
    rw [ite_eq_left ha, map_smul, wickOccupationCut_apply, ite_eq_left hCount]
  · rw [ite_eq_right ha, map_zero]

end QG.Scalar.Integration.RegisteredSplitting
