import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyDensity

/-! Zero extension of finite-mode Dirichlet data into the canonical energy domain. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel.Null Set
open scoped Classical NNReal Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationWaveDirichlet {B : ℝ} (hB : 0 < B) (S : Finset ModeIndex) (f : Profile)
    (hc : ∀ m ∈ S, ∀ s ∈ Icc 0 B, ContDiffAt ℝ 1 (f m) s)
    (hz : ∀ m ∈ S, f m 0 = 0 ∧ f m B = 0) :
    let F : Profile := fun m => if m ∈ S then (Ioo 0 B).indicator (f m) else 0
    energyDomain true B F ∧ ∀ m ∈ S, EqOn (F m) (f m) (Icc 0 B) := by
  intro F
  have hAgree (m : ModeIndex) (hm : m ∈ S) : EqOn (F m) (f m) (Icc 0 B) := by
    intro t ht
    change (if m ∈ S then (Ioo 0 B).indicator (f m) else 0) t = f m t
    rw [ite_eq_left hm]
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, indicator_of_notMem (by simp), (hz m hm).1]
    · rcases ht.2.eq_or_lt with hEnd | hEnd
      · rw [hEnd, indicator_of_notMem (by simp), (hz m hm).2]
      · exact indicator_of_mem (show t ∈ Ioo 0 B from ⟨h0, hEnd⟩) _
  have hRegular (m : ModeIndex) (hm : m ∈ S) : ContDiffOn ℝ 1 (f m) (Icc 0 B) :=
    fun _ ht => (hc m hm _ ht).contDiffWithinAt
  let weight (m : ModeIndex) : ℝ := ((m.degree : ℝ)+1)^4
  have hWeight (m : ModeIndex) : 0 < weight m := by dsimp [weight]; positivity
  have hBound (m : ModeIndex) (hm : m ∈ S) :
      ∃ C : ℝ≥0, ∀ t ∈ Icc 0 B, ‖deriv (f m) t‖ * weight m ≤ C := by
    have hDeriv : ContinuousOn (deriv (f m)) (Icc 0 B) := fun t ht =>
      ((hc m hm t ht).derivWithin (m := 0) (by norm_num)).continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hDeriv
    refine ⟨(C * weight m).toNNReal, fun t ht => ?_⟩
    exact (mul_le_mul_of_nonneg_right (hC t ht) (hWeight m).le).trans (Real.le_coe_toNNReal _)
  choose M hM using hBound
  let bound (m : ↥S) : ℝ≥0 := M m m.property
  let C : ℝ≥0 := S.attach.sup bound
  refine ⟨faceEnergyDomain_of_decay hB ?_ ?_ (C := (C : ℝ)) ?_, hAgree⟩
  · intro m
    by_cases hm : m ∈ S
    · change Measurable (if m ∈ S then (Ioo 0 B).indicator (f m) else 0) ∧ _
      rw [ite_eq_left hm]
      refine ⟨?_, fun t ht => by simp [F, hm, indicator_of_notMem ht]⟩
      simpa only [piecewise_eq_indicator] using
        ((hRegular m hm).continuousOn.mono Ioo_subset_Icc_self).measurable_piecewise
          (g := (0 : ℝ → ℝ)) continuousOn_const measurableSet_Ioo
    · refine ⟨?_, fun t _ => ?_⟩
      · simpa only [F, ite_eq_right hm, Pi.zero_def] using (measurable_const (a := (0 : ℝ)))
      · simp [F, hm]
  · intro m
    by_cases hm : m ∈ S
    · have hC : ContDiffOn ℝ 1 (f m) (uIcc 0 B) := by
        simpa only [uIcc_of_le hB.le] using hRegular m hm
      apply hC.absolutelyContinuousOnInterval.congr
      simpa only [uIcc_of_le hB.le] using (hAgree m hm).symm
    · rw [show F m = 0 from ite_eq_right hm]
      exact contDiffOn_const.absolutelyContinuousOnInterval
  · intro m t ht
    by_cases hm : m ∈ S
    · have hGerm : F m =ᶠ[𝓝 t] f m :=
        (isOpen_Ioo.eventually_mem ht).mono fun _ hx => hAgree m hm (Ioo_subset_Icc_self hx)
      rw [hGerm.deriv_eq]
      apply (le_div_iff₀ (hWeight m)).mpr
      exact (hM m hm t (Ioo_subset_Icc_self ht)).trans
        (NNReal.coe_le_coe.mpr (Finset.le_sup (f := bound) (Finset.mem_attach S ⟨m, hm⟩)))
    · rw [show F m = 0 from ite_eq_right hm]
      simp only [Pi.zero_def, deriv_const, norm_zero]
      positivity

end QG.Scalar.Measurements.Stations
