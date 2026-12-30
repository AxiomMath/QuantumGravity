import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellFourier

/-! Continuity of the actual total-momentum difference density. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

private theorem trialShellPairChart_continuous (m n : ℕ) :
    Continuous (trialShellPairChart m n) := by
  change Continuous (fun z : Space3 × (Space3 × (Shell m × Shell n)) =>
    (Fin.snoc (α := fun _ => Space3) z.2.2.1 (z.1 - ∑ i, z.2.2.1 i),
      Fin.snoc (α := fun _ => Space3) z.2.2.2 (z.2.1 - ∑ j, z.2.2.2 j)))
  refine Continuous.prodMk ?_ ?_
  · apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
    · fun_prop
    · fun_prop
  · apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
    · fun_prop
    · fun_prop

private theorem trialShellPairChart_symm_continuous (m n : ℕ) :
    Continuous (trialShellPairChart m n).symm := by
  change Continuous (fun z : Shell (m+1) × Shell (n+1) =>
    (∑ i, z.1 i, (∑ j, z.2 j, (fun i : Fin m => z.1 i.castSucc,
      fun j : Fin n => z.2 j.castSucc))))
  fun_prop

/-- A continuous compactly supported Cartesian kernel has a continuous
total-momentum difference density at the common momentum constraint. -/
theorem trialShellDifferenceDensity_continuousAt (m n : ℕ)
    {F : Shell (m+1) × Shell (n+1) → ℂ}
    (hF : Continuous F) (hK : HasCompactSupport F) :
    ContinuousAt (trialMomentumDifferenceDensity
      ((volume : Measure (Shell m)).prod (volume : Measure (Shell n)))
      (F ∘ trialShellPairChart m n)) 0 := by
  let e := trialShellPairChart m n
  let G := F ∘ e
  let K := tsupport F
  let B := (Prod.snd ∘ e.symm) '' K
  have hB : IsCompact B := hK.image (continuous_snd.comp (trialShellPairChart_symm_continuous m n))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  let envelope := B.indicator (fun _ => max C 0)
  let ν := (volume : Measure Space3).prod ((volume : Measure (Shell m)).prod (volume : Measure (Shell n)))
  have : IsFiniteMeasureOnCompacts (volume : Measure (Shell m)) :=
    inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure (Fin m → Space3)))
  have : IsFiniteMeasureOnCompacts (volume : Measure (Shell n)) :=
    inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure (Fin n → Space3)))
  have : SFinite (volume : Measure (Shell m)) := inferInstanceAs (SFinite (volume : Measure (Fin m → Space3)))
  have : SFinite (volume : Measure (Shell n)) := inferInstanceAs (SFinite (volume : Measure (Fin n → Space3)))
  have : IsFiniteMeasureOnCompacts ν := by dsimp [ν]; infer_instance
  have henv : Integrable envelope ν :=
    (integrable_indicator_iff hB.measurableSet).2
      (integrableOn_const hB.measure_lt_top.ne)
  have hcont : Continuous G := hF.comp (trialShellPairChart_continuous m n)
  apply trialMomentumDifferenceDensity_continuousAt _ G envelope henv
  · exact Eventually.of_forall fun d =>
      (hcont.comp (continuous_const.add continuous_fst |>.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun d => Eventually.of_forall fun z => by
      by_cases h : F (e (d + z.1,z)) = 0
      · change ‖F (e (d + z.1,z))‖ ≤ envelope z
        rw [h, norm_zero]
        exact indicator_nonneg (fun _ _ => le_max_right _ _) _
      · have hk : e (d + z.1,z) ∈ K := subset_closure h
        have hb : z ∈ B := ⟨_, hk, by simp⟩
        change ‖F (e (d + z.1,z))‖ ≤ envelope z
        exact (hC _ hk).trans (by simp [envelope, hb])
  · exact Eventually.of_forall fun z =>
      (hcont.comp ((continuous_id.add continuous_const).prodMk continuous_const)).continuousAt

end QG.Scalar.Scattering
