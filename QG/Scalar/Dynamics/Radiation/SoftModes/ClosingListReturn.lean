import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra
import QG.Scalar.Fields.Returns.Laws.ClosingConcatenation

/-! Exact concatenation of the canonical quadratic returns after pulse peeling. -/

noncomputable section

open Filter MeasureTheory
open scoped Interval

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Scalar.Fields
open Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

private theorem toEnergy_add (c : Constants) (f g : Amp) :
    toEnergy c (f + g) = toEnergy c f + toEnergy c g := by
  funext k
  simp only [toEnergy, weightedAmp, Pi.add_apply, smul_add]

private theorem toEnergy_flight (c : Constants) (T : ℝ) (f : Amp) :
    toEnergy c (freeFlight T f) = freeFlight T (toEnergy c f) := by
  funext k i
  simp only [toEnergy, weightedAmp, Pi.smul_apply, freeFlight, Complex.real_smul]
  ring

private theorem toEnergy_zero (c : Constants) : toEnergy c (0 : Amp) = 0 := by
  funext k i
  simp [toEnergy, weightedAmp]

private theorem toEnergy_ae_injective {c : Constants} {f g : Amp}
    (h : toEnergy c f =ᵐ[volume] toEnergy c g) : f =ᵐ[volume] g := by
  have hnonzero : ∀ᵐ k : Space3 ∂volume, k ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [h, hnonzero] with k hk hne
  have hweight : Real.sqrt (c.hbar * ‖k‖) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos c.quantum (norm_pos_iff.mpr hne))).ne'
  change Real.sqrt (c.hbar * ‖k‖) • f k = Real.sqrt (c.hbar * ‖k‖) • g k at hk
  funext i
  have hi := congrFun hk i
  simp only [Pi.smul_apply, Complex.real_smul] at hi
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hweight) hi

private theorem energyData_sub_label (c : Constants) (z u : Label) :
    energyData c (z - u) = energyData c z - energyData c u := by
  funext k
  simp only [energyData, amplitude_sub_label, toEnergy, weightedAmp, Pi.sub_apply, smul_sub]

private theorem followSecondVariation_merge (G : Phase → Phase) (c : Constants)
    (v : Amp) (q : Phase) (u a : Label) (t : ℝ) (tail : History) :
    followSecondVariation G c ((a, 0) :: (u - a, t) :: tail) v q =
      followSecondVariation G c ((u, t) :: tail) v q := by
  have hk : v + energyData c a + energyData c (u - a) = v + energyData c u := by
    rw [energyData_sub_label]
    abel
  simp only [followSecondVariation, freeFlight_zero, phaseFreeFlight_zero,
    intervalIntegral.integral_same, add_zero, hk]

/-- The inserted compensation has zero wait and its energy label merges
with the next kick in the quadratic variation. -/
theorem closingList_followSecondVariation (G : Phase → Phase) (c : Constants)
    (T : ℝ) (z : Label) (hz : Annular (amplitude c.hbar z))
    (u : Label) (t : ℝ) (tail : History) (v : Amp) (q : Phase) :
    followSecondVariation G c
        (closingPulse c T z hz ++ closingRest c T z hz u t tail) v q =
      followSecondVariation G c ((z, T) :: (u, t) :: tail) v q := by
  simp only [closingPulse, closingRest, List.cons_append, List.nil_append]
  rw [followSecondVariation, followSecondVariation_merge]
  rfl

/-- All choices of canonical returns for the original list, the pulse, and
the remainder satisfy the same Lebesgue almost-everywhere sum. -/
theorem closingList_returnWave {c : Constants} {x : Realized c} (B : Canonical.Background x)
    {T t : ℝ} {z u : Label} {tail : History}
    (hz : Annular (amplitude c.hbar z)) (hd : closing c ((z, T) :: (u, t) :: tail))
    {r r₁ r₂ : Amp} (hr : Canonical.ReturnWave B ((z, T) :: (u, t) :: tail) r)
    (h₁ : Canonical.ReturnWave B (closingPulse c T z hz) r₁)
    (h₂ : Canonical.ReturnWave B (closingRest c T z hz u t tail) r₂) :
    r =ᵐ[volume] freeFlight (duration (closingRest c T z hz u t tail)) r₁ + r₂ := by
  let p := closingPulse c T z hz
  let d := closingRest c T z hz u t tail
  have hp : closing c p := closingPulse_closing c T z hz
  have hs : closing c d := closingRest_closing hz hd
  have hpd := closing_append hp hs
  obtain ⟨R, hR⟩ := returnWave_of_closing B (p ++ d) hpd
  obtain ⟨G, hG, hGeq, hGid⟩ := vacuum_gradient_extension B
  have he : coordinates 0 (toEnergy c r) = coordinates 0 (toEnergy c R) := by
    rw [closing_returnWave_coefficient B hd hr, closing_returnWave_coefficient B hpd hR]
    rw [scaled_history_second_variation B hG hGeq hGid,
      scaled_history_second_variation B hG hGeq hGid,
      closingList_followSecondVariation]
  apply toEnergy_ae_injective (c := c)
  rw [toEnergy_add, toEnergy_flight]
  have h₁X := freeFlight_X (duration d) (h₁.2.1 0)
  apply Canonical.SmallBranch.ae_eq_of_coordinates_eq (j := 0) (hr.2.1 0) (x_add h₁X (h₂.2.1 0))
  rw [he, closing_append_returnWave_coefficient B hp hs h₁ h₂ hR,
    coordinates_add h₁X (h₂.2.1 0), phaseFreeFlight_coordinates _ (h₁.2.1 0)]

private theorem returnWave_ae_zero {c : Constants} {x : Realized c} {B : Canonical.Background x}
    {d : History} {r : Amp} (hr : Canonical.ReturnWave B d r)
    (h : coordinates 0 (toEnergy c r) = 0) : r =ᵐ[volume] 0 := by
  apply toEnergy_ae_injective (c := c)
  rw [toEnergy_zero]
  apply Canonical.SmallBranch.ae_eq_of_coordinates_eq (j := 0) (hr.2.1 0) (x_zero 0)
  rw [h, coordinates_zero]

theorem closingList_nil_returnWave {c : Constants} {x : Realized c} (B : Canonical.Background x)
    {r : Amp} (hr : Canonical.ReturnWave B [] r) : r =ᵐ[volume] 0 := by
  obtain ⟨G, hG, hGeq, hGid⟩ := vacuum_gradient_extension B
  apply returnWave_ae_zero hr
  rw [closing_returnWave_coefficient B (takeZeroReturn c) hr,
    scaled_history_second_variation B hG hGeq hGid]
  simp [followSecondVariation]

theorem closingList_singleton_returnWave {c : Constants} {x : Realized c} (B : Canonical.Background x)
    {z : Label} {t : ℝ} {r : Amp} (hd : closing c [(z, t)])
    (hr : Canonical.ReturnWave B [(z, t)] r) : r =ᵐ[volume] 0 := by
  have hE : energyData c z = energyData c 0 := by
    rw [energyData, closing_singleton_amplitude_zero hd, energyData, amplitude_zero_label]
  obtain ⟨R, hR⟩ := returnWave_of_closing B (idleHistory t) (idleHistory_closing c t)
  obtain ⟨G, hG, hGeq, hGid⟩ := vacuum_gradient_extension B
  apply returnWave_ae_zero hr
  rw [← idleHistory_returnWave_coefficient B t hR,
    closing_returnWave_coefficient B hd hr,
    closing_returnWave_coefficient B (idleHistory_closing c t) hR,
    scaled_history_second_variation B hG hGeq hGid,
    scaled_history_second_variation B hG hGeq hGid]
  simp only [idleHistory, followSecondVariation, hE]

/-- A pulse with zero initial amplitude has no canonical return, for any signed wait. -/
theorem closingList_idlePulse_returnWave {c : Constants} {x : Realized c}
    (B : Canonical.Background x) {z : Label} {t : ℝ} {r : Amp}
    (hz : Annular (amplitude c.hbar z)) (hz₀ : amplitude c.hbar z = 0)
    (hr : Canonical.ReturnWave B (closingPulse c t z hz) r) : r =ᵐ[volume] 0 := by
  have hE : energyData c z = energyData c 0 := by
    rw [energyData, hz₀, energyData, amplitude_zero_label]
  obtain ⟨R, hR⟩ := returnWave_of_closing B (idleHistory t) (idleHistory_closing c t)
  obtain ⟨G, hG, hGeq, hGid⟩ := vacuum_gradient_extension B
  apply returnWave_ae_zero hr
  rw [← idleHistory_returnWave_coefficient B t hR,
    closing_returnWave_coefficient B (closingPulse_closing c t z hz) hr,
    closing_returnWave_coefficient B (idleHistory_closing c t) hR,
    scaled_history_second_variation B hG hGeq hGid,
    scaled_history_second_variation B hG hGeq hGid]
  simp only [closingPulse, idleHistory, followSecondVariation, hE, phaseFreeFlight_zero,
    intervalIntegral.integral_same, add_zero]

end QG.Scalar.Dynamics.Radiation
