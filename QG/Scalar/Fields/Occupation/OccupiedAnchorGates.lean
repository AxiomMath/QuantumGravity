import QG.Scalar.Fields.Occupation.OccupiedPhysicalInputs
import QG.Scalar.Fields.Transfers.MovingDyadicGate

/-! The sharp and wide smooth windows of the occupied anchor. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel ScalarModel.BH Recognition
open private intervalStep intervalStep_spec from QG.Scalar.Fields.Occupation.NumberRow
open private normalizedScheduleGate_le normalizedScheduleGate_ge
  scheduleGateAngle_full from QG.Scalar.Fields.Transfers.MovingDyadicGate
open private reached_prefix_mass_pos from QG.Scalar.Fields.Returns.Gap.RareReturnReachedPrefixSupport

private def anchorWideProfile (u : ℝ) : ℝ :=
  intervalStep (46/100) (1/2) u * (1 - intervalStep 2 (21/10) u)

private theorem anchorWideProfile_unit {u : ℝ} (hu : u ∈ Icc (1/2 : ℝ) 2) :
    anchorWideProfile u = 1 := by
  have hIn := intervalStep_spec (by norm_num : (46/100 : ℝ) < 1/2)
  have hOut := intervalStep_spec (by norm_num : (2 : ℝ) < 21/10)
  rw [anchorWideProfile, hIn.2.2.2.2 u hu.1, hOut.2.2.2.1 u hu.2, sub_zero, mul_one]

private theorem anchorWideProfile_range (u : ℝ) : anchorWideProfile u ∈ Icc (0 : ℝ) 1 := by
  unfold anchorWideProfile intervalStep
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr (Real.smoothTransition.le_one _)),
    (mul_le_of_le_one_left (sub_nonneg.mpr (Real.smoothTransition.le_one _))
      (Real.smoothTransition.le_one _)).trans (sub_le_self _ (Real.smoothTransition.nonneg _))⟩

/-- The common normalized narrow gate on the physical energy of a dyad. -/
def anchorChi (c : Constants) (i : Fin 3) (j : ℕ) (e : ℝ) : ℝ :=
  normalizedScheduleGate (e / (c.mass * anchorDyad i j))

/-- The wide gate is one on the narrow support and lies inside the
original wider class window. -/
def anchorPi (c : Constants) (i : Fin 3) (j : ℕ) (e : ℝ) : ℝ :=
  anchorWideProfile (e / (c.mass * anchorDyad i j))

theorem anchorChi_smooth (c : Constants) (i : Fin 3) (j : ℕ) : ContDiff ℝ ∞ (anchorChi c i j) :=
  normalizedScheduleGate_smooth.comp (contDiff_id.div_const _)

theorem anchorPi_smooth (c : Constants) (i : Fin 3) (j : ℕ) : ContDiff ℝ ∞ (anchorPi c i j) := by
  unfold anchorPi anchorWideProfile intervalStep
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem anchorChi_borel (c : Constants) (i : Fin 3) (j : ℕ) :
    IsBoundedBorel (fun e => (anchorChi c i j e : ℂ)) := by
  refine ⟨(anchorChi_smooth c i j).continuous.measurable.complex_ofReal, 1, fun e => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold anchorChi normalizedScheduleGate
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans
    (Real.abs_cos_le_one _)

theorem anchorPi_borel (c : Constants) (i : Fin 3) (j : ℕ) :
    IsBoundedBorel (fun e => (anchorPi c i j e : ℂ)) := by
  refine ⟨(anchorPi_smooth c i j).continuous.measurable.complex_ofReal, 1, fun e => ?_⟩
  have h := anchorWideProfile_range (e / (c.mass * anchorDyad i j))
  rw [Complex.norm_real, anchorPi, Real.norm_of_nonneg h.1]
  exact h.2

theorem anchorPi_one_of_chi_ne_zero (c : Constants) (i : Fin 3) (j : ℕ) {e : ℝ}
    (he : anchorChi c i j e ≠ 0) : anchorPi c i j e = 1 := by
  apply anchorWideProfile_unit
  exact ⟨(lt_of_not_ge fun h => he (normalizedScheduleGate_le h)).le,
    (lt_of_not_ge fun h => he (normalizedScheduleGate_ge h)).le⟩

theorem anchorPi_support (c : Constants) (i : Fin 3) (j : ℕ) :
    tsupport (anchorPi c i j) ⊆ anchorWindow c i j := by
  let b := c.mass * anchorDyad i j
  have hb : 0 < b := mul_pos reached_prefix_mass_pos (by unfold anchorDyad; positivity)
  have hSupport : Function.support (anchorPi c i j) ⊆ Icc ((46/100 : ℝ)*b) ((21/10 : ℝ)*b) := by
    intro e he
    have hIn := intervalStep_spec (by norm_num : (46/100 : ℝ) < 1/2)
    have hOut := intervalStep_spec (by norm_num : (2 : ℝ) < 21/10)
    have h₁ : (46/100 : ℝ) ≤ e / b := by
      by_contra! h
      exact he (by change anchorWideProfile (e/b) = 0; rw [anchorWideProfile, hIn.2.2.2.1 _ h.le, zero_mul])
    have h₂ : e / b ≤ (21/10 : ℝ) := by
      by_contra! h
      exact he (by change anchorWideProfile (e/b) = 0; rw [anchorWideProfile, hOut.2.2.2.2 _ h.le,
        sub_self, mul_zero])
    exact ⟨(le_div_iff₀ hb).mp h₁, (div_le_iff₀ hb).mp h₂⟩
  intro e he
  have h := closure_minimal hSupport isClosed_Icc he
  exact ⟨(show (45/100 : ℝ)*b < (46/100 : ℝ)*b by gcongr; norm_num).trans_le h.1,
    h.2.trans_lt (show (21/10 : ℝ)*b < (22/10 : ℝ)*b by gcongr; norm_num)⟩

/-- On body-unit energies at least one, the natural-index windows give
the whole square partition. The three classes enumerate these dyads. -/
theorem anchorChi_partition (c : Constants) {e : ℝ} (he : c.mass ≤ e) :
    HasSum (fun j : ℕ => normalizedScheduleGate (e / (c.mass * r j)) ^ 2) 1 := by
  have hm : 0 < c.mass := reached_prefix_mass_pos
  have h₀ : dyadicScheduleLow 0 (e/c.mass) = 0 := by
    have h : 1 ≤ e / c.mass := (le_div_iff₀ hm).mpr (by simpa only [one_mul] using he)
    unfold dyadicScheduleLow
    rw [show r 0 = 1 by simp [r], div_one, scheduleGateAngle_full (by linarith),
      Real.cos_pi_div_two]
  simpa only [dyadicScheduleGate, Nat.zero_le, ite_true, div_div, h₀,
    zero_pow (by decide : 2 ≠ 0), sub_zero] using (dyadicScheduleGate_partition 0 (e/c.mass)).1

end QG.Scalar.Fields.OccupiedSandwich
