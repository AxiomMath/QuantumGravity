import QG.Scalar.Measurements.Survey.Apparatus.PilotPriceMixture
import QG.Scalar.Measurements.Survey.Apparatus.PilotPriceTrace

/-! The canonical pilot price from the original chronological variation budget. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal Interval

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Recognition Witness
open ScalarModel.Stations (Record prefixRecord)
open QG.Scalar.Laboratory.NativePilotTree (histories)
open private prefixWeight_columns switchVariation_eq_integral sectorMean_le_full from QG.Scalar.Measurements.Survey.Apparatus.PilotPriceEnergy
open private pilot_read_abs pilot_switchTrace from QG.Scalar.Measurements.Survey.Apparatus.PilotPriceTrace

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}
  {i : Fin 6} {r : Record}

private theorem pilot_billedWork_le (ρ : State x.H) (j : Fin (T.arms i r).P) (t : ℝ) :
    let a := T.arms i r
    billedWork (pilotDrive T i r j) (pilotPowerPrefix T i r j) ρ (L * a.start) (L * a.stop) t ≤
      ENNReal.ofReal (PilotAdmission.prefixWeight T ρ i r) *
        switchVariation (pilotDrive T i r j) (L * a.start) (L * a.stop) (L * a.stop) := by
  let a := T.arms i r
  let p := PilotAdmission.prefixWeight T ρ i r
  have hp : 0 ≤ p := (prefixWeight_columns (T := T) ρ i r).nonneg fun _ => sq_nonneg _
  let V := pilotDrive T i r j
  let R := pilotPowerPrefix T i r j
  change billedWork V R ρ _ _ t ≤ _
  unfold billedWork inputWork operatorInputWork switchVariation
  simp only [min_self]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine max_le ?_ ?_
  · refine (lintegral_mono (g := fun s => ENNReal.ofReal p * ENNReal.ofReal ‖deriv V s‖) ?_).trans
      (lintegral_mono_set (Icc_subset_Icc_right (min_le_left _ _)))
    intro s
    change ENNReal.ofReal (inputPower V R ρ s) ≤ ENNReal.ofReal p * ENNReal.ofReal ‖deriv V s‖
    rw [← ENNReal.ofReal_mul hp]
    exact ENNReal.ofReal_le_ofReal (max_le (mul_nonneg hp (norm_nonneg _))
      ((le_abs_self _).trans (pilot_read_abs ρ j s _)))
  · refine (lintegral_mono (g := fun s => ENNReal.ofReal p * ENNReal.ofReal ‖deriv V s‖) ?_).trans
      (lintegral_mono_set (Icc_subset_Icc_right (min_le_left _ _)))
    intro s
    change ENNReal.ofReal (operatorInputPower V R ρ s) ≤ ENNReal.ofReal p * ENNReal.ofReal ‖deriv V s‖
    rw [← ENNReal.ofReal_mul hp]
    exact ENNReal.ofReal_le_ofReal
      (((le_abs_self _).trans (pilot_read_abs ρ j s _)).trans
        (mul_le_mul_of_nonneg_left (operatorPower_norm V s) hp))

private theorem pilotStageVariation_sum (ρ : State x.H) (i : Fin 6) :
    pilotStageVariation T ρ i = ∑ r ∈ T.records.image (fun r => prefixRecord r i),
      ∑ j : Fin (T.arms i r).P, let a := T.arms i r
        ENNReal.ofReal (a.weights j ^ 2) * (ENNReal.ofReal (PilotAdmission.prefixWeight T ρ i r) *
          switchVariation (pilotDrive T i r j) (L * a.start) (L * a.stop) (L * a.stop)) :=
  Finset.sum_coe_sort (histories T i.val) (fun r : Record =>
    ∑ j : Fin (T.arms i r).P, let a := T.arms i r
      ENNReal.ofReal (a.weights j ^ 2) * (ENNReal.ofReal (PilotAdmission.prefixWeight T ρ i r) *
        switchVariation (pilotDrive T i r j) (L * a.start) (L * a.stop) (L * a.stop)))

/-- The original bill, with arbitrary stops in each record, is bounded by
the sum of the original full stage variations. -/
theorem pilotPowerBill_le_stageVariation (ρ : State x.H) (stop : Fin 6 → Record → ℝ) :
    pilotPowerBill T ρ stop ≤ ∑ i, pilotStageVariation T ρ i := by
  unfold pilotPowerBill
  apply Finset.sum_le_sum
  intro i _
  rw [pilotStageVariation_sum]
  apply Finset.sum_le_sum
  intro r _
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul' le_rfl (pilot_billedWork_le ρ j (stop i r))

private theorem pilot_driveMax_le (traces : AuthorizedSwitchTraces T) (hL : 0 < L) (ρ : State x.H)
    (i : Fin 6) (r : NativePilot.Prefix T i) (j : Fin (T.arms i r.val).P)
    {t : ℝ} (ht : t ∈ Icc (L * (T.arms i r.val).start) (L * (T.arms i r.val).stop)) :
    let a := T.arms i r.val
    ENNReal.ofReal (max 0 (ρ.read (pilotPowerPrefix T i r.val j t (pilotDrive T i r.val j t))).re) ≤
      ENNReal.ofReal (PilotAdmission.prefixWeight T ρ i r.val) *
        switchVariation (pilotDrive T i r.val j) (L * a.start) (L * a.stop) (L * a.stop) := by
  let V := pilotDrive T i r.val j
  let a := T.arms i r.val
  have tr : SwitchTrace V (L * a.start) (L * a.stop) := pilot_switchTrace traces hL i r j
  have hp : 0 ≤ PilotAdmission.prefixWeight T ρ i r.val :=
    (prefixWeight_columns (T := T) ρ i r.val).nonneg fun _ => sq_nonneg _
  have hNorm : ENNReal.ofReal ‖V t‖ ≤ switchVariation V (L * a.start) (L * a.stop) (L * a.stop) := by
    calc
      _ ≤ switchVariation V (L * a.start) (L * a.stop) t := by
        rw [switchVariation_eq_integral tr ht]
        have hPrim := tr.primitive t ht
        rw [tr.endpoints.1, sub_zero] at hPrim
        rw [hPrim]
        exact ENNReal.ofReal_le_ofReal (intervalIntegral.norm_integral_le_integral_norm ht.1)
      _ ≤ _ := by
        unfold switchVariation
        rw [min_self]
        exact lintegral_mono_set (Icc_subset_Icc_right (min_le_left _ _))
  refine le_trans ?_ (mul_le_mul' le_rfl hNorm)
  rw [← ENNReal.ofReal_mul hp]
  exact ENNReal.ofReal_le_ofReal (max_le (mul_nonneg hp (norm_nonneg _))
    ((le_abs_self _).trans (pilot_read_abs ρ j t _)))

private theorem pilot_drive_le_stageVariation (traces : AuthorizedSwitchTraces T) (hL : 0 < L)
    (ρ : State x.H) (i : Fin 6) (time : Record → ℝ)
    (hTime : ∀ r, time r ∈ Icc (L * (T.arms i r).start) (L * (T.arms i r).stop))
    {B : ℝ} (hB : 0 ≤ B) (hBudget : pilotStageVariation T ρ i ≤ ENNReal.ofReal B) :
    (∑ r ∈ T.records.image (fun r => prefixRecord r i), ∑ j : Fin (T.arms i r).P,
      (T.arms i r).weights j ^ 2 * (ρ.read (pilotPowerPrefix T i r j (time r) (pilotDrive T i r j (time r)))).re) ≤ B := by
  let F (r : Record) (j : Fin (T.arms i r).P) :=
    (ρ.read (pilotPowerPrefix T i r j (time r) (pilotDrive T i r j (time r)))).re
  let S := T.records.image (fun r => prefixRecord r i)
  have hMax (r : Record) (j : Fin (T.arms i r).P) : 0 ≤ (T.arms i r).weights j ^ 2 * max 0 (F r j) :=
    mul_nonneg (sq_nonneg _) (le_max_left _ _)
  have hSum : ENNReal.ofReal (∑ r ∈ S, ∑ j, (T.arms i r).weights j ^ 2 * max 0 (F r j)) ≤
      ENNReal.ofReal B := by
    refine le_trans ?_ hBudget
    rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => Finset.sum_nonneg fun j _ => hMax r j)]
    rw [pilotStageVariation_sum]
    apply Finset.sum_le_sum
    intro r hr
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hMax r j)]
    apply Finset.sum_le_sum
    intro j _
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_le_mul' le_rfl (pilot_driveMax_le traces hL ρ i ⟨r, hr⟩ j (hTime r))
  refine (Finset.sum_le_sum fun r (_ : r ∈ S) => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (le_max_right 0 (F r j)) (sq_nonneg _)).trans ?_
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hSum
  rwa [ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun j _ => hMax r j)] at h

private theorem pilotFraction_mem (hL : 0 < L) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (i : Fin 6) (r : Record) :
    L * ((1 - u) * (T.arms i r).start + u * (T.arms i r).stop) ∈
      Icc (L * (T.arms i r).start) (L * (T.arms i r).stop) := by
  let a := T.arms i r
  refine ⟨mul_le_mul_of_nonneg_left ?_ hL.le, mul_le_mul_of_nonneg_left ?_ hL.le⟩
  · linarith only [mul_le_mul_of_nonneg_left a.forward.le hu.1]
  · linarith only [mul_le_mul_of_nonneg_left a.forward.le (sub_nonneg.mpr hu.2)]

private theorem pilotBudget_nonneg (T : PilotPlan w P N L C) (hL : 0 < L) :
    0 ≤ C * c.hbar * (N : ℝ) ^ 4 / (L * b) := by
  have hWindow := (T.limits.2.2 0 0).2.2
  unfold Window at hWindow
  dsimp only at hWindow
  have hBand : ((T.bands 0).high : ℝ) ≤ C * T.K 0 := by
    simpa only [ite_eq_left (by decide : (0 : Fin 6).val < 2)] using hWindow.2.2.2.2.1
  have hSite := hWindow.2.2.2.2.2
  have hFrequency : 0 ≤ T.K 0 := by
    cases h : T.sites 0 0 with
    | rim f y p =>
        rw [h] at hSite
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hp, _⟩ := hSite
        exact hp ▸ norm_nonneg p
    | grazing y p u date frame =>
        rw [h] at hSite
        exact False.elim (by have hi := hSite.2.1; omega)
  have hHigh : 0 < ((T.bands 0).high : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2)
      ((T.bands 0).degrees.1.trans (T.bands 0).degrees.2)
  have hC : 0 < C := pos_of_mul_pos_left (hHigh.trans_le hBand) hFrequency
  have hb : 0 < b := (P.D P.center).regular.2.2.2.2.1
  exact div_nonneg (mul_nonneg (mul_nonneg hC.le c.quantum.le) (by positivity))
    (mul_nonneg hL.le hb.le)

/-- The original switch traces and chronological variation budget imply
every component of the canonical price at the original pilot entrance. -/
theorem pilotPrice_of_switch_variation (traces : AuthorizedSwitchTraces T) (hL : 0 < L)
    (ρ : State x.H) {base : ℝ} (incoming : MeanBound ρ x.D.energy base)
    (budget : ∑ i, pilotStageVariation T ρ i ≤ ENNReal.ofReal (C * c.hbar * (N : ℝ) ^ 4 / (L * b))) :
    PilotPrice T ρ base := by
  let B := C * c.hbar * (N : ℝ) ^ 4 / (L * b)
  have budgetNonneg : 0 ≤ B := pilotBudget_nonneg T hL
  refine ⟨fun i r hr j => pilotPowerTrace_of_switch traces hL i ⟨r, hr⟩ j,
    fun stop => (pilotPowerBill_le_stageVariation ρ stop).trans budget,
    fun i u hu => ?_⟩
  let time (r : Record) := L * ((1 - u) * (T.arms i r).start + u * (T.arms i r).stop)
  have hTime (r) := pilotFraction_mem (T := T) hL hu i r
  have hStage : pilotStageVariation T ρ i ≤ ENNReal.ofReal B :=
    (Finset.single_le_sum (f := pilotStageVariation T ρ) (fun _ _ => zero_le) (Finset.mem_univ i)).trans budget
  refine ⟨pilot_drive_le_stageVariation traces hL ρ i time hTime budgetNonneg hStage, ?_⟩
  obtain ⟨σ, hm, hRead⟩ := pilotMixture_exists (T := T) ρ i time
  refine ⟨σ, ⟨?_, add_nonneg incoming.2 budgetNonneg⟩, hRead⟩
  rw [hm, ENNReal.ofReal_add incoming.2 budgetNonneg]
  exact (sectorMean_le_full traces ρ hL i time hTime).trans (add_le_add incoming.1 budget)

end QG.Scalar.Laboratory.NativePilotAdmission
