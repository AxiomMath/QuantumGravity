import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationRemovalEnergy

/-! Expand the original exact total and annular sectors in their physical columns. -/

noncomputable section
open scoped BigOperators Classical InnerProductSpace
open Filter MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition Oscillator
open private countNumberSector countNumberSector_adjoint from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private countMiddleOccupations mem_countMiddleOccupations countMiddleEmbedding from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountMiddle
open private wickOccupationCut wickOccupationCut_adjoint wickOccupationCut_sector from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationCreator

variable {J : Type*} [Fintype J] [DecidableEq J] (dim : J → ℕ)
  {H : Hilbert} (S : Sectors H) {d : ℕ}
  (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
  (ρ : (Σ j, Fin (dim j)) ≃ Fin d)
  (band : J → Set Space3) (hb : ∀ j, MeasurableSet (band j))
  (hs : ∀ j (i : Fin (dim j)), ∀ᵐ p ∂volume, p ∉ band j → e (ρ ⟨j, i⟩) p = 0)
  (hd : ∀ j k, j ≠ k → Disjoint (band j) (band k))

omit [Fintype J] [DecidableEq J] in
private def occupationEquiv : (∀ j, Occupation (dim j)) ≃ Occupation d where
  toFun := responseCalibrationFlatten dim ρ
  invFun := fun b j i => b (ρ ⟨j,i⟩)
  left_inv a := by
    funext j i
    change responseCalibrationFlatten dim ρ a (ρ ⟨j, i⟩) = a j i
    unfold responseCalibrationFlatten
    rw [ρ.symm_apply_apply]
  right_inv b := by
    funext i
    exact congrArg b (ρ.apply_symm_apply i)

include ho hs hd

/-- A vector in the original exact total and annular sectors is already a
finite sum of joint occupation columns. The spectator coefficient remains
in the original exact sectors and vanishes beyond every original annular count. -/
theorem responseCalibration_original_sector_expansion (m : ℕ) (n : J → ℕ) (x : H.E)
    (hm : countNumberSector S m x = x)
    (hn : ∀ j, ((relativeEntry_countBandNumber (band j) (hb j)).spectral S).P {(n j : ℝ)} x = x) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    let V (a : ∀ j, Occupation (dim j)) := T.V (responseCalibrationFlatten dim ρ a)
    ∃ (R : Finset (∀ j, Occupation (dim j))) (u : (∀ j, Occupation (dim j)) → T.rem.E),
      (∑ a ∈ R, V a (u a)) = x ∧
      (∀ a ∈ R, level (responseCalibrationFlatten dim ρ a) ≤ m) ∧
      (∀ a ∈ R, ∀ j, ∑ i, a j i ≤ n j) ∧
      (∀ a ∈ R, countNumberSector S m (V a (u a)) = V a (u a)) := by
  classical
  intro T V
  let F := occupationEquiv dim ρ
  let P := countNumberSector S m
  let R₀ := (countMiddleOccupations m).map F.symm.toEmbedding
  let R := R₀.filter fun a => ∀ j, ∑ i, a j i ≤ n j
  let E (a : ∀ j, Occupation (dim j)) := countMiddleEmbedding T (F a)
  let u (a : ∀ j, Occupation (dim j)) := (E a).adjoint x
  have hcut := congrArg ContinuousLinearMap.adjoint (wickOccupationCut_sector S e he ho m m le_rfl)
  rw [ContinuousLinearMap.adjoint_comp, countNumberSector_adjoint S m, wickOccupationCut_adjoint] at hcut
  have hsum : (∑ a ∈ R₀, V a (u a)) = x := by
    rw [Finset.sum_map]
    change (∑ b ∈ countMiddleOccupations m, T.V (F (F.symm b))
      ((countMiddleEmbedding T (F (F.symm b))).adjoint x)) = x
    simp only [F.apply_symm_apply]
    have h := DFunLike.congr_fun hcut x
    change wickOccupationCut T m (P x) = P x at h
    rw [hm] at h
    simpa only [wickOccupationCut, sum_apply, ContinuousLinearMap.comp_apply, countMiddleEmbedding,
      LinearIsometry.coe_toContinuousLinearMap] using h
  have hZero (a : ∀ j, Occupation (dim j)) (h : ¬ ∀ j, ∑ i, a j i ≤ n j) : u a = 0 := by
    obtain ⟨j, hj⟩ := not_forall.mp h
    exact (responseCalibration_joint_original_columns dim S e he ho ρ band hb hs hd n x hn a j).2
      (lt_of_not_ge hj)
  have hSum : (∑ a ∈ R, V a (u a)) = x := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a ha hna => ?_
    rw [hZero a (fun h => hna (Finset.mem_filter.mpr ⟨ha, h⟩)), map_zero]
  refine ⟨R, u, hSum, ?_, fun a ha => (Finset.mem_filter.mp ha).2, ?_⟩
  · intro a ha
    obtain ⟨b, hb', hF⟩ := Finset.mem_map.mp (Finset.mem_filter.mp ha).1
    have hF' : responseCalibrationFlatten dim ρ a = b := by
      change F.symm b = a at hF
      rw [← hF]
      exact F.apply_symm_apply _
    rw [hF']
    exact (mem_countMiddleOccupations m b).mp hb'
  · intro a _
    have hIn : ∀ i : Fin d, (true : Bool) = true →
        ∀ᵐ p ∂volume, p ∉ (Set.univ : Set Space3) → e i p = 0 :=
      fun _ _ => ae_of_all _ fun _ h => (h (Set.mem_univ _)).elim
    have hOut : ∀ i : Fin d, (true : Bool) = false →
        ∀ᵐ p ∂volume, p ∈ (Set.univ : Set Space3) → e i p = 0 := fun _ h => nomatch h
    have hcomm : ((E a).comp (E a).adjoint).comp P = P.comp ((E a).comp (E a).adjoint) := by
      dsimp only [P]
      rw [responseCalibration_countNumberSector_univ]
      exact responseCalibration_mixed_count_column_event S e he ho MeasurableSet.univ
        (fun _ => true) hIn hOut (F a) (A := {(m : ℝ)}) (measurableSet_singleton _)
    have h := DFunLike.congr_fun hcomm x
    change E a ((E a).adjoint (P x)) = P (V a (u a)) at h
    rw [hm] at h
    exact h.symm

/-- The divided removal array on an arbitrary vector in the original
physical count sectors, including all modes outside the finite list. -/
theorem responseCalibration_original_removal_array_le {k : ℕ} (ann : Fin k → J)
    (m : ℕ) (r : ℝ) (n : J → ℕ) (x : H.E)
    (hm : countNumberSector S (m + k) x = x)
    (hn : ∀ j, ((relativeEntry_countBandNumber (band j) (hb j)).spectral S).P {(n j : ℝ)} x = x) :
    (∑ i : ResponseCalibrationModeChoices dim ann,
      ‖(responseCalibrationCreateWord dim S e he ρ m r (responseCalibrationAssignedWord dim ann i)).adjoint x‖^2) ≤
      (∏ j, (n (ann j) : ℝ) / r^2) * ‖x‖^2 := by
  obtain ⟨R, u, hx, hlevel, hann, htot⟩ :=
    responseCalibration_original_sector_expansion dim S e he ho ρ band hb hs hd (m+k) n x hm hn
  simpa only [hx] using responseCalibration_divided_removal_array_le
    dim S e he ho ρ ann m r R u n hann hlevel htot

end QG.Scalar.Fields
