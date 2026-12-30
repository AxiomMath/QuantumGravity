import QG.Scalar.Dynamics.Einstein.MarkedWords.UnderSplit

/-! The part above an ordinary energy cap consists of retained rows with large dyad. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private face_energy_read selected_unique from QG.Scalar.Dynamics.Radiation.Shifts.ClosingListShiftFaces
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

set_option autoImplicit false

/-- Splitting an `Under` column at a fixed multiple of its ordinary price
leaves only retained rows with ordinary dyad at least the original price. -/
theorem Under.high_rows {c : Constants} (R : ShiftRows c) {K : ℝ} (hK : 1 ≤ K) :
    ∃ D ≥ (1 : ℝ), ∀ j v, R.Under (K * r j) v →
      ∃ u w, v = u + w ∧ ‖u‖ ≤ ‖v‖ ∧ ‖w‖ ≤ ‖v‖ ∧ ShiftCap c (D * r j) u ∧
        R.Under (K * r j) w ∧ R.Retained (K * r j) w ∧
        ∀ i, R.col w i ≠ 0 → r j ≤ (2 : ℝ)^i.2.2 := by
  obtain ⟨B, _, hRow⟩ := sharp_shift_rows_price c R.hC R.hR
  let D := max K B
  have hD : 1 ≤ D := hK.trans (le_max_left _ _)
  refine ⟨D, hD, fun j v hv => ?_⟩
  let E := (base c).F.energy
  let u := E.P (Iic (D * r j)) v
  let w := E.P (Ioi (D * r j)) v
  have hj₀ := zero_le_one.trans (r_one_le j)
  have hUpper : K * r j ≤ D * r j := mul_le_mul_of_nonneg_right (le_max_left _ _) hj₀
  have hwSupport : Supported (base c) w (fun _ k σ =>
      D * r j < (freeTotal c.hbar k).1 ∧ ∃ i, R.Selected i k σ ∧ r i.2.1 ≤ K * r j) := by
    intro n
    filter_upwards [face_energy_read (c := c) (measurableSet_Ioi (a := D*r j)) v n, hv n]
      with k hRead hUnder σ hNZ
    have hHigh : D * r j < (freeTotal c.hbar k).1 := by
      by_contra h
      exact hNZ ((hRead σ).trans (ite_eq_right h))
    have hOrig : (base c).F.wave n v k σ ≠ 0 := by
      rwa [show (base c).F.wave n w k σ = (base c).F.wave n v k σ from
        (hRead σ).trans (ite_eq_left hHigh)] at hNZ
    exact ⟨hHigh, (hUnder σ hOrig).resolve_left (not_le.mpr (hUpper.trans_lt hHigh))⟩
  have hwPrice : R.Priced (K * r j) w := (R.priced_iff_supported).mpr (by
    intro n
    filter_upwards [hwSupport n] with k hk σ hNZ i hi
    obtain ⟨l, hl, hp⟩ := (hk σ hNZ).2
    rwa [selected_unique R hi hl])
  have hwTop : E.P (Ioi R.top) w = w := by
    apply wave_extensionality (base c).F
    intro n
    filter_upwards [face_energy_read (c := c) (measurableSet_Ioi (a := R.top)) w n, hwSupport n]
      with k hRead hk
    funext σ
    rw [hRead]
    split_ifs with hAbove
    · rfl
    · symm
      by_contra hNZ
      obtain ⟨i, hi, _⟩ := (hk σ hNZ).2
      exact hAbove (R.selected_test hi).1
  have hwSum := (responseRetained_coverage_iff (x := base c) completedSectors R.C R.R₀
    R.patch R.top R.order rfl w).mpr (by
    intro n
    filter_upwards [hwSupport n] with k hk σ _ hFail
    by_contra hNZ
    obtain ⟨i, hi, _⟩ := (hk σ hNZ).2
    exact hFail i (R.selected_test hi).2)
  change HasSum (R.col w) (E.P (Ioi R.top) w) at hwSum
  rw [hwTop] at hwSum
  have hSplit := outer_projection_compl E (measurableSet_Iic (a := D*r j)) v
  rw [compl_Iic] at hSplit
  have hu : ShiftCap c (D * r j) u := by
    change (E.P (Iic (D*r j)) * E.P (Iic (D*r j))) v = u
    rw [← E.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  have hwUnder : R.Under (K * r j) w := by
    intro n
    exact (hwSupport n).mono fun _ hk σ hNZ => Or.inr (hk σ hNZ).2
  refine ⟨u, w, hSplit.symm, (fromSpectral E).contract measurableSet_Iic v,
    (fromSpectral E).contract measurableSet_Ioi v, hu, hwUnder, R.retained_of_sum hwPrice hwSum, ?_⟩
  intro i hi
  by_contra hSmall
  have hRowCap : ShiftCap c (B * (2 : ℝ)^i.2.2) (R.col w i) :=
    (hRow R.patch R.top R.order w i hi).2.2.2
  have hCapped : ShiftCap c (D * r j) (R.col w i) :=
    hRowCap.mono (mul_le_mul (le_max_right K B) (le_of_not_ge hSmall)
    (zpow_nonneg (by norm_num) _) (zero_le_one.trans hD))
  unfold ShiftCap at hCapped
  apply hi
  apply wave_eq_zero (base c).F
  intro n
  have hRead := face_energy_read (c := c) (measurableSet_Iic (a := D*r j)) (R.col w i) n
  rw [hCapped] at hRead
  let obs := responseRetainedObservable c R.C R.R₀ R.patch
  have hEvent := obs.event completedSectors _ (responseRetainedEvent_measurable R.top R.order i) w n
  filter_upwards [hRead, hwSupport n, hEvent] with k hRead hk hCol
  funext σ
  change (base c).F.wave n (R.col w i) k σ = (0 : ℂ)
  by_cases hHigh : D * r j < (freeTotal c.hbar k).1
  · exact (hRead σ).trans (ite_eq_right (not_le.mpr hHigh))
  · have hZero : completedSectors.wave n w k σ = 0 := by
      by_contra hNZ
      exact hHigh (hk σ hNZ).1
    exact (hCol σ).trans (by rw [hZero, ite_self])

end QG.Scalar.Dynamics.Radiation.ShiftRows
