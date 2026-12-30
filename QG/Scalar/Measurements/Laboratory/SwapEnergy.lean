import QG.Scalar.Measurements.Laboratory.ElementaryCut
import QG.Scalar.Measurements.Laboratory.SourceGuards
import QG.Scalar.Laboratory.Controls.HighPackets

/-! Physical-energy windows for the source and target of the laboratory swap. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab ScalarModel.BH Boson Canonical
open Scattering.RadialRegistration (base)
open private labelBand_radius_le from QG.Scalar.Laboratory.Controls.LabFrameOccupation
open private freeTotal_eq_mass_mul energyProjection_of_shell mass_pos
  from QG.Scalar.BlackHoles.Binding.Vacancies.PhysicalBindingShiftGraph
open private carrier_atTop from QG.Scalar.Laboratory.Controls.HighPackets

set_option autoImplicit false

private theorem energyWindow_of_supported (c : Constants) (j : ℕ) (v : completedHilbert.E)
    (hv : BodyPlacement.Supported (base c) v (fun _ k _ =>
      baseMass j - 5 ≤ Body.energy c k ∧ Body.energy c k ≤ baseMass j + 6)) :
    (base c).F.energy.P (Set.Icc (c.mass * baseMass j / 2) (2*c.mass*baseMass j)) v = v := by
  have hBase : 4780 ≤ baseMass j := by
    unfold baseMass
    linarith only [QG.Scalar.Laboratory.one_le_carrier j]
  apply energyProjection_of_shell (base c) measurableSet_Icc v
  intro n
  filter_upwards [hv n] with k hk a ha
  obtain ⟨hLower, hUpper⟩ := hk a ha
  rw [freeTotal_eq_mass_mul]
  constructor
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hBase, hLower]) mass_pos.le
  · rw [mul_comm (2 : ℝ) c.mass, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hBase, hUpper]) mass_pos.le

/-- The laboratory source lies in the physical-energy window. -/
theorem projection_energyWindow (c : Constants) (j : ℕ) (hj : 2 ≤ j)
    (D : Labels (base c) j) (P : Op completedHilbert) (h : projection D P)
    (v : completedHilbert.E) :
    (base c).F.energy.P (Set.Icc (c.mass * baseMass j / 2) (2*c.mass*baseMass j))
      (P v) = P v := by
  apply energyWindow_of_supported
  intro n
  filter_upwards [projection_supported h v n] with k hk a ha
  have hw := labelBand_radius_le hj
  obtain ⟨hLower, hUpper, _, _⟩ := multiplier_window hj (hk a ha)
  exact ⟨by linarith only [hw, hLower], by linarith only [hw, hUpper]⟩

/-- The target patch lies in the same physical-energy window. -/
theorem target_energyWindow (c : Constants) (j : ℕ) (v : completedHilbert.E)
    (hv : BodyPlacement.Supported (base c) v (fun n k _ =>
      (n = 5 ∨ n = 6) ∧ baseMass j - 2 ≤ Body.energy c k ∧
        Body.energy c k ≤ baseMass j + 2)) :
    (base c).F.energy.P (Set.Icc (c.mass * baseMass j / 2) (2*c.mass*baseMass j)) v = v := by
  apply energyWindow_of_supported
  intro n
  filter_upwards [hv n] with k hk a ha
  obtain ⟨_, hLower, hUpper⟩ := hk a ha
  exact ⟨by linarith only [hLower], by linarith only [hUpper]⟩

/-- The energy windows meeting a cutoff admit a common linear upper bound. -/
theorem energy_window_price (c : Constants) :
    ∃ C ≥ (1 : ℝ), ∀ b ≥ (1 : ℝ),
      b - 1 ≤ C * b ^ (1 : ℝ) - 1 ∧
        ∃ F : Finset ℕ,
          (∀ j ∈ F, 2*c.mass*baseMass j ≤ C * b ^ (1 : ℝ) - 1) ∧
          ∀ j ∉ F, b - 1 < c.mass * baseMass j / 2 := by
  refine ⟨4, by norm_num, ?_⟩
  intro b hb
  simp only [Real.rpow_one]
  refine ⟨by linarith only [hb], ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (carrier_atTop.eventually_ge_atTop (b / c.mass))
  have hMass : 0 < c.mass := mass_pos
  have hLate (j : ℕ) (hj : N ≤ j) : b - 1 < c.mass * baseMass j / 2 := by
    have hCarrier : carrier j ≤ baseMass j / 2 := by
      unfold baseMass
      linarith only [QG.Scalar.Laboratory.one_le_carrier j]
    have hLow : b ≤ c.mass * carrier j := by
      rw [mul_comm]
      exact (div_le_iff₀ hMass).mp (hN j hj)
    rw [mul_div_assoc]
    exact (sub_lt_self b zero_lt_one).trans_le
      (hLow.trans (mul_le_mul_of_nonneg_left hCarrier hMass.le))
  let F := (Finset.range N).filter (fun j => c.mass * baseMass j / 2 ≤ b - 1)
  refine ⟨F, ?_, ?_⟩
  · intro j hj
    have hEnd := (Finset.mem_filter.mp hj).2
    linarith only [hEnd]
  · intro j hj
    by_contra! h
    have hPrefix : j < N := lt_of_not_ge fun hge => (not_le_of_gt (hLate j hge)) h
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hPrefix, h⟩)

end QG.Scalar.Measurements.Laboratory
