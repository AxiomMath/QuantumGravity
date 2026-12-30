import QG.Scalar.Measurements.Stations.Writing.StationWriterPilotDates
import QG.Scalar.Measurements.Survey.Rim.StationPilotCap

/-! A common six-arm schedule with the bands and the physical writer. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set QG.ScalarModel.Shares QG.Canonical.PilotSettings QG.Canonical.StationSources
open QG.ScalarModel.Stations (frequency)

set_option autoImplicit false

/-- Changing the offsets preserves the dates and the geometry of the schedule. -/
private def installedScheduleWithOffsets {A : Design} {κ O : Fin 6 → ℝ}
    {N : ℕ} {t₀ C : ℝ} (B : PilotChosenSchedule A κ N t₀ C) (hO : ∀ i, 0 ≤ O i) :
    PilotChosenSchedule (stationPilotDesign A O hO C) κ N t₀ C where
  ready := B.ready
  finish := B.finish
  start := B.start
  stop := B.stop
  ready_eq := B.ready_eq
  ready_pos := B.ready_pos
  finish_pos := B.finish_pos
  finish_lt := B.finish_lt
  ready_lt_start := B.ready_lt_start
  stop_lt_finish := B.stop_lt_finish
  forward := B.forward
  ordered := B.ordered
  rimStartFactor_pos := B.rimStartFactor_pos
  rimStart := B.rimStart
  rimStop := B.rimStop
  grazingStart := B.grazingStart
  grazingStop := B.grazingStop
  dateGap := B.dateGap
  dateInside := B.dateInside
  bumpInside := B.bumpInside
  bumpApart := B.bumpApart
  constant_pos := B.constant_pos
  rimFactor := B.rimFactor
  width := B.width
  depth := B.depth
  sine := B.sine

/-- Fix the carriers first, then choose a common cap threshold for the
bands, the switch dates, and the physical writer. -/
theorem pilotInstalledSchedule {d D b : ℝ} (hd : 0 < d) (hD : d < D) (hb : 0 < b)
    (carrierFloor : ℝ) :
    ∃ (κ : Fin 6 → ℝ) (M : ℝ), 1 ≤ M ∧ (∀ i, carrierFloor < κ i ∧ 1 ≤ κ i ∧ κ i ≤ M) ∧
    ∀ (A : Design) {t₀ : ℝ}, 0 < t₀ → t₀ ≤ b/24 →
    ∃ C₀ ≥ (1:ℝ), ∀ C ≥ C₀, ∀ᶠ N : ℕ in atTop,
      let K := fun i => κ i * frequency N i
      (∀ i, 1 ≤ K i ∧ frequency N i ≤ K i) ∧
      (∀ i j : Fin 6, 2 ≤ i.val → 2 ≤ j.val → M⁻¹ ≤ K i/K j ∧ K i/K j ≤ M) ∧
      ∃ _Z : PilotChosenBands N C d D 2 K M, ∀ (O : Fin 6 → ℝ) (hO : ∀ i, 0 ≤ O i),
      ∃ B : PilotChosenSchedule (stationPilotDesign A O hO C) κ N t₀ C,
        B.finish ≤ b/24 ∧ (∀ k : Scale N, Adequate k C → 3*(stationWriterWidth k b/2) ≤ B.ready) ∧
        ∀ i : Fin 6, 2 ≤ i.val → ∀ s,
          bumpDates (A.endBump N i) (pilotChosenGrazingDate t₀ i s) ⊆
            Icc (pilotChosenGrazingStart t₀ i) (pilotChosenGrazingStop t₀ i) := by
  obtain ⟨κ, M, Cbands, _, _, hκ, _, bands⟩ := exists_pilotChosenBands hd hD carrierFloor 2
  have hM : 1 ≤ M := (hκ 0).2.1.trans (hκ 0).2.2
  have hκpos (i : Fin 6) : 0 < κ i := zero_lt_one.trans_le (hκ i).2.1
  refine ⟨κ, M, hM, hκ, ?_⟩
  intro A t₀ ht₀ hTime
  obtain ⟨Cdates, _, dates⟩ :=
    exists_pilotChosenSchedule A κ hκpos ht₀ (fun _ => 0) (Asymptotics.isLittleO_zero _ _)
  refine ⟨max 1 (max Cbands Cdates), le_max_left _ _, ?_⟩
  intro C hC
  have hCaps : max Cbands Cdates ≤ C := (le_max_right _ _).trans hC
  have hCpos : 0 < C := zero_lt_one.trans_le ((le_max_left _ _).trans hC)
  obtain ⟨Nbands, hBands⟩ := bands C ((le_max_left _ _).trans hCaps)
  obtain ⟨Ndates, hDates⟩ := dates C ((le_max_right _ _).trans hCaps)
  filter_upwards [eventually_ge_atTop Nbands, eventually_ge_atTop Ndates, eventually_ge_atTop (1:ℕ),
    stationWriter_before_ready hb hCpos κ (hκpos 0)] with N hNb hNd hN hWriter
  intro K
  obtain ⟨Z⟩ := hBands N hNb
  obtain ⟨B, _⟩ := hDates N hNd
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hFrequency (i : Fin 6) : 1 ≤ frequency N i := by
    unfold frequency
    split <;> exact Real.one_le_rpow hNr (by norm_num)
  refine ⟨?_, ?_, Z, ?_⟩
  · intro i
    have hCarrier : frequency N i ≤ K i :=
      le_mul_of_one_le_left (zero_le_one.trans (hFrequency i)) (hκ i).2.1
    exact ⟨(hFrequency i).trans hCarrier, hCarrier⟩
  · intro i j hi hj
    have hCommon : frequency N i = frequency N j := by
      simp only [frequency, ite_eq_right (not_lt_of_ge hi), ite_eq_right (not_lt_of_ge hj)]
    have hFreqPos : 0 < frequency N j := zero_lt_one.trans_le (hFrequency j)
    have hRatio : K i/K j = κ i/κ j := by
      change (κ i * frequency N i)/(κ j * frequency N j) = κ i/κ j
      rw [hCommon, mul_div_mul_right _ _ hFreqPos.ne']
    rw [hRatio]
    constructor
    · rw [← one_div]
      exact (div_le_div_of_nonneg_left zero_le_one (hκpos j) (hκ j).2.2).trans
        (div_le_div_of_nonneg_right (hκ i).2.1 (hκpos j).le)
    · exact (div_le_iff₀ (hκpos j)).mpr
        ((hκ i).2.2.trans (le_mul_of_one_le_right (zero_le_one.trans hM) (hκ j).2.1))
  · intro O hO
    refine ⟨installedScheduleWithOffsets B hO, B.finish_lt.le.trans hTime, ?_, ?_⟩
    · intro k hk
      change 3*(stationWriterWidth k b/2) ≤ B.ready
      rw [B.ready_eq]
      exact (hWriter k hk).2
    · intro i hi s
      simpa only [B.grazingStart i hi, B.grazingStop i hi] using B.bumpInside i hi s

end QG.Scalar.Measurements.Stations
