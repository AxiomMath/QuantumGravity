import QG.Scalar.Laboratory.Controls.LabDiagonal
import QG.Scalar.Integration.Operations.ScheduledClock

/-! The actual laboratory diagonal on the two stages of one schedule. -/

noncomputable section

open Filter Set QG.Canonical.Timing
open scoped Topology

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.ScalarModel.Lab QG.Scalar.Integration

/-- The common laboratory clock uses the canonical dyad at each index and
the same multiple of four links for both presets. An arbitrary family of
eventually available fixed-stage tests may be retained on that diagonal. -/
theorem exists_labRegisteredCalendar (ready : ℕ → ℕ → Prop)
    (hready : ∀ k, ∀ᶠ j in atTop, ready j k) :
    ∃ C : LabCalendar,
      (∀ j, C.span j = physicalS j) ∧ Tendsto C.links atTop atTop ∧
      Tendsto C.quarter atTop atTop ∧
      subpower atTop physicalS (fun j => (C.links j : ℝ)) 0 ∧
      Tendsto (fun j => (C.quarter j : ℝ)⁻¹) atTop (𝓝[>] 0) ∧
      ∀ᶠ j in atTop, ready j (C.quarter j - 1) := by
  obtain ⟨k, hn, _, hk, hsub, htol, h⟩ := exists_labDiagonal ready hready
  let C : LabCalendar := ⟨id, fun j => k j + 1, fun j => Nat.succ_pos (k j)⟩
  exact ⟨C, fun _ => rfl, hn, hk, hsub, htol, by simpa [C] using h⟩

private theorem labStageRadius_inverse_le {A : ScheduleInputs} {n : ℕ} {R : ℝ}
    (h : A.stage n R) : (R ^ ScheduleInputs.exponent n)⁻¹ ≤ 2 / ((n : ℝ) + 1) := by
  have hPos : 0 < R ^ ScheduleInputs.exponent n :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le h.1) _
  have hOne : 1 ≤ R ^ ScheduleInputs.exponent n :=
    Real.one_le_rpow h.1 (ScheduleInputs.exponent_pos n).le
  rw [inv_eq_one_div]
  exact (div_le_div_iff₀ hPos (by positivity)).mpr (by
    linarith only [hOne, h.2.2.2.2])

private theorem labStage_width {S δ : ℝ} {n : ℕ} (hS : 0 < S) (hn : 1 ≤ n)
    (hδ : 2001 / (n : ℝ) ≤ δ) : 2 * S / (n : ℝ)^4 < δ * window S n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnP : 0 < (n : ℝ) := zero_lt_one.trans_le hnR
  have hPrice : (2001 : ℝ) ≤ δ * n := (div_le_iff₀ hnP).mp hδ
  have hCube : (n : ℝ) ≤ (n : ℝ)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hnR (by decide : 1 ≤ 3)
  have hδP : 0 ≤ δ := (div_nonneg (by norm_num) hnP.le).trans hδ
  have hCut : 2000 < δ * (n : ℝ)^3 := (by norm_num : (2000 : ℝ) < 2001).trans_le
    (hPrice.trans (mul_le_mul_of_nonneg_left hCube hδP))
  change 2 * S / (n : ℝ)^4 < δ * (S / n / 10 / 100)
  field_simp [hnP.ne']
  nlinarith only [hCut]

/-- One vanishing tolerance on the selected stage and its successor.
Both presets use that tolerance at their original physical clock speed
and retain every requested extra date inside the laboratory slab. -/
theorem LabRegisteredCalendar.meshes_on_selected_stages (C : LabCalendar)
    (hLinks : Tendsto C.links atTop atTop) (A : ScheduleInputs)
    (D : ℕ → ℝ → ℝ) (hD : ∀ j, subpower atTop id (D j) 0)
    (S : StageSchedule (A.withClockDisplacement C D hD)) :
    ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝[>] 0) ∧
      ∀ᶠ R in atTop, ∀ j ∈ ({S.index R, S.index R + 1} : Set ℕ),
      ∀ {ι : Type} (W : Wiring ι) (side : Rails ι) (s : Program) (z : Check)
        (extra : List ℝ), extra.length ≤ 8 →
        (∀ a ∈ extra, a ∈ Icc (-C.span j) (4 * C.span j)) →
        ∃ k : ℕ, ∃ dates : Fin (k+1) → ℝ,
          mesh dates (-C.span j) (4 * C.span j) (C.span j) (C.links j) ∧
          (∀ a ∈ commands s (C.span j) (C.links j),
            traversed dates (C.span j) (δ R) (ScheduleInputs.clockSpeed (S.index R) R * |D j R|)
              (C.links j) a) ∧
          (∀ a ∈ (z.steps W side (C.span j) (C.links j)).map Prod.snd,
            traversed dates (C.span j) (δ R) (ScheduleInputs.clockSpeed (S.index R) R * |D j R|)
              (C.links j) a) ∧
          ∀ a ∈ extra, a ∈ range dates := by
  let δ (R : ℝ) := 2 / ((S.index R : ℝ) + 1) +
    2001 / (C.links (S.index R) : ℝ) + 2001 / (C.links (S.index R + 1) : ℝ)
  have hL (j : ℕ) : 0 < (C.links j : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) (C.links_ge j))
  have hδ (R : ℝ) : 0 < δ R := by
    dsimp only [δ]
    exact add_pos (add_pos (by positivity) (div_pos (by norm_num) (hL _)))
      (div_pos (by norm_num) (hL _))
  have hSucc (j : ℕ) : Tendsto (fun R => S.index R + j) atTop atTop :=
    tendsto_atTop.mpr fun n => ((tendsto_atTop.mp S.indexTop) n).mono fun R h =>
      h.trans (Nat.le_add_right _ _)
  have hN : Tendsto (fun R => (S.index R : ℝ) + 1) atTop atTop := by
    have hCast : Tendsto (fun R => ((S.index R + 1 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (hSucc 1)
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one] using hCast
  have hT (j : ℕ) (a : ℝ) : Tendsto (fun R => a / (C.links (S.index R + j) : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun R => (C.links (S.index R + j) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (hLinks.comp (hSucc j))
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp h).const_mul a
  have hB : Tendsto (fun R => 2 / ((S.index R : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hN).const_mul 2
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, Nat.add_zero, zero_add] using ((hB.add (hT 0 2001)).add (hT 1 2001))
  refine ⟨δ, tendsto_nhdsWithin_iff.mpr ⟨hδ0, .of_forall hδ⟩, ?_⟩
  filter_upwards [S.indexEventually, hδ0.eventually_lt_const (zero_lt_one : (0 : ℝ) < 1)]
    with R hR hδ₁ j hj ι W side s z extra hCount hExtra
  have hj' : j ≤ S.index R + 1 := by
    rcases hj with h | h
    · simp [h]
    · exact (Set.mem_singleton_iff.mp h).le
  have hinv : (R ^ ScheduleInputs.exponent (S.index R))⁻¹ ≤ δ R := by
    refine (labStageRadius_inverse_le hR).trans ?_
    dsimp only [δ]
    linarith only [div_nonneg (show 0 ≤ (2001 : ℝ) by norm_num) (hL (S.index R)).le,
      div_nonneg (show 0 ≤ (2001 : ℝ) by norm_num) (hL (S.index R + 1)).le]
  have hWidth : 2 * C.span j / (C.links j : ℝ)^4 < δ R * window (C.span j) (C.links j) := by
    apply labStage_width (C.span_pos j) ((by decide : 1 ≤ 4).trans (C.links_ge j))
    rcases hj with h | h
    · change j = S.index R at h
      subst j
      dsimp only [δ]
      linarith only [div_nonneg (show 0 ≤ (2 : ℝ) by norm_num) (by positivity : 0 ≤ (S.index R : ℝ) + 1),
        div_nonneg (show 0 ≤ (2001 : ℝ) by norm_num) (hL (S.index R + 1)).le]
    · rw [Set.mem_singleton_iff.mp h]
      dsimp only [δ]
      linarith only [div_nonneg (show 0 ≤ (2 : ℝ) by norm_num) (by positivity : 0 ≤ (S.index R : ℝ) + 1),
        div_nonneg (show 0 ≤ (2001 : ℝ) by norm_num) (hL (S.index R)).le]
  exact C.meshForPresets j W side s z extra hCount hExtra
    (C.displacement_of_stage A D hD hR hj' hinv) hWidth hδ₁.le

end QG.Scalar.Laboratory
