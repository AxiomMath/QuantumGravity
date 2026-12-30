import QG.Scalar.Measurements.NullFaces.Flux.FaceEnergyCore
import QG.Scalar.Measurements.Stations.Waves.StationWaveModeSum

/-! Finite smooth approximation within the odd summand of the null profiles. -/

noncomputable section

open Filter Set
open scoped BigOperators Classical ContDiff ENNReal Topology

namespace QG.Scalar.Fields

open ScalarModel.Null QG.Scalar.Measurements.Stations
open private modeHalfSq halfSq_eq_tsum modeHalfSq_zero completed_restrict_modes
  from QG.Scalar.Measurements.Stations.Waves.StationWaveModeSum

set_option autoImplicit false

theorem flight_odd_approx {B : ℝ} (hB : 0 < B) {F : Profile} (hF : completed B F)
    (hOdd : ∀ j, j.type ≠ .odd → F j = 0) :
    ∀ ε > (0:ℝ), ∃ (s : Finset ModeIndex) (g : ModeIndex → ℝ → ℝ),
      (∀ j ∈ s, j.type = .odd ∧ ContDiff ℝ ∞ (g j) ∧ tsupport (g j) ⊆ Ioo 0 B) ∧
      halfNorm (F - ∑ j ∈ s, (fun m => if m = j then g j else 0 : Profile)) < ε := by
  classical
  intro ε hε
  let δ := ε ^ 2 / 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨G, hG, hApprox⟩ := hF.2.2 δ hδ
  have hCost : (∑' j, modeHalfSq (F j)) ≠ ⊤ := by
    rw [← halfSq_eq_tsum]
    exact hF.2.1.ne
  have hSmallTails := ENNReal.tendsto_tsum_compl_atTop_zero hCost
  obtain ⟨modes, hModes⟩ :=
    (hSmallTails.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))).exists
  let s := modes.filter (fun j => j.type = .odd)
  let T : Profile := ∑ j ∈ s, (fun m => if m = j then G j else 0 : Profile)
  have hTrunc (j : ModeIndex) : T j = if j ∈ s then G j else 0 := by
    simp only [T, Finset.sum_apply, Finset.sum_ite_eq]
  have hHead : (∑ j ∈ modes, modeHalfSq ((F - T) j)) ≤ halfSq (F - G) := calc
    _ ≤ ∑ j ∈ modes, modeHalfSq ((F - G) j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      by_cases ho : j.type = .odd
      · have hj' : j ∈ s := Finset.mem_filter.mpr ⟨hj, ho⟩
        simp only [Pi.sub_apply, hTrunc, ite_eq_left hj', le_refl]
      · have hj' : j ∉ s := fun h => ho (Finset.mem_filter.mp h).2
        simp only [Pi.sub_apply, hTrunc, ite_eq_right hj', hOdd j ho, sub_zero,
          modeHalfSq_zero, zero_le]
    _ ≤ _ := by
      rw [halfSq_eq_tsum]
      exact ENNReal.sum_le_tsum modes
  have hTail : (∑' j : {j // j ∉ modes}, modeHalfSq ((F - T) j)) < ENNReal.ofReal δ := by
    refine lt_of_eq_of_lt (tsum_congr fun j => ?_) hModes
    have hj : j.val ∉ s := fun h => j.property (Finset.mem_filter.mp h).1
    simp only [Pi.sub_apply, hTrunc, ite_eq_right hj, sub_zero]
  have hErr : halfSq (F - T) < ENNReal.ofReal (ε ^ 2) := by
    rw [halfSq_eq_tsum, ← ENNReal.sum_add_tsum_compl modes]
    have hHeadLe := hHead.trans hApprox.le
    refine (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hHeadLe)
      hHeadLe hTail).trans_eq ?_
    rw [← ENNReal.ofReal_add hδ.le hδ.le, add_halves]
  have hGCompleted := (faceEnergyDomain_smooth (positive := false) hB hG).1
  have hTCompleted : completed B T := by
    convert completed_restrict_modes hGCompleted (fun j => j ∈ s) using 1
    funext j
    by_cases hj : j ∈ s
    · simp only [hTrunc, ite_eq_left hj]
    · simp only [hTrunc, ite_eq_right hj]
  have hDiff := QG.Scalar.Laboratory.completed_sub_profiles hF hTCompleted
  obtain ⟨_, _, hInside, hSupport⟩ := hG.1
  refine ⟨s, G, fun j hj => ⟨(Finset.mem_filter.mp hj).2, contDiff_infty.mpr (hG.2.1 j),
    (hSupport j).trans hInside⟩, ?_⟩
  have hReal := (ENNReal.toReal_lt_toReal hDiff.2.1.ne ENNReal.ofReal_ne_top).mpr hErr
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at hReal
  change Real.sqrt (halfSq (F - T)).toReal < ε
  calc
    _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hReal
    _ = ε := Real.sqrt_sq hε.le

end QG.Scalar.Fields
