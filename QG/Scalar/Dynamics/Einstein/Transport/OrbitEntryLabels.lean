import QG.Scalar.Dynamics.Einstein.Transport.OrbitLabels
import QG.Scalar.Dynamics.Einstein.Fluctuations.FittedCentre
import QG.Scalar.Dynamics.Radiation.Trials.BroadEntry

/-! Uniform moment bounds and radial interval estimates at unit
strength. The finite initial part is absorbed separately at each
order before using all orders simultaneously. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Laboratory (newton_energy_label)
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private bare_norm_le_weighted from QG.Scalar.Integration.Calibration.CalibrationPhysicalLabelBudget
open private opening_interval_stage_price from QG.Scalar.Dynamics.Einstein.Opening.OpeningArcIntervals

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {L : ℕ → ℝ} {x : ℕ → Amp}

theorem orbit_bounded_input (hx : BroadEntry c L (fun _ => 1) x) :
    MiddleInput (fun _ => 1) x := by
  simpa only [abs_one] using hx.input

private theorem orbit_moment_bounds (hx : MiddleInput (fun _ => 1) x) (m : ℕ) :
    ∃ D ≥ (0 : ℝ), ∀ n, normAmp (weightAmp (labelWeight m) (x n)) ≤ D := by
  obtain ⟨D,hD,h⟩ := hx.size m
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let f n := normAmp (weightAmp (labelWeight m) (x n))
  obtain ⟨B,hB⟩ := ((finite_Iio N).image f).bddAbove
  refine ⟨max D B,hD.trans (le_max_left ..),fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact (hB (mem_image_of_mem f hn)).trans (le_max_right ..)
  · exact (hN n hn).trans (by rw [mul_one]; exact le_max_left ..)

theorem orbit_entry_labels (W : Windows) (hL : Tendsto L atTop atTop)
    (hx : BroadEntry c L (fun _ => 1) x) :
    let y := fun n => toEnergy c (x n)
    FittedCentre c L y ∧ OrbitLabels c L y ∧ BroadIntervals c W L y := by
  intro y
  have h := orbit_bounded_input hx
  choose D hD hW using orbit_moment_bounds h
  let M m := Real.sqrt c.hbar * D (m+1)
  have hM (m : ℕ) : 0 ≤ M m := mul_nonneg (Real.sqrt_nonneg _) (hD _)
  have energy (n m : ℕ) := newton_energy_label c m (h.valid n) (h.weighted n (m+1))
  have smooth (n : ℕ) : SmoothEnergy (y n) := fun m => (energy n m).1
  have valid (n : ℕ) : Amplitude (toAmp c (y n)) :=
    amplitude_of_ae_eq (h.valid n) (toAmp_toEnergy c (x n)).symm
  have size (n m : ℕ) : xNorm m (y n) ≤ M m :=
    (energy n m).2.trans (mul_le_mul_of_nonneg_left (hW _ n) (Real.sqrt_nonneg _))
  have bare (n : ℕ) : normAmp (toAmp c (y n)) ≤ D 0 :=
    (normAmp_ae_eq (toAmp_toEnergy c (x n))).trans_le
      ((bare_norm_le_weighted (h.valid n) 0 (h.weighted n 0)).trans (hW _ n))
  refine ⟨⟨smooth,valid,?_⟩,⟨.of_forall fun n => ⟨smooth n,valid n⟩,⟨M,hM,.of_forall size⟩,?_⟩,?_⟩
  · intro m ε hε
    filter_upwards [((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop (D 0+M m)] with n hn
    have h₀ : 0 ≤ normAmp (toAmp c (y n)) + xNorm m (y n) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [zero_add,abs_of_nonneg h₀]
    exact (add_le_add (bare n) (size n m)).trans hn
  · filter_upwards [((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20000)).comp hL).eventually_ge_atTop
      (D 0)] with n hn
    exact (bare n).trans hn
  · obtain ⟨K,hK,hI⟩ := hx.intervals
    filter_upwards [hI,hL.eventually (opening_interval_stage_price W hK)]
      with n hi hp lo high h₀ h₁ h₂ h₃
    exact (hi lo high h₀ h₁ h₂ h₃).trans hp

end QG.Scalar.Dynamics.Einstein
