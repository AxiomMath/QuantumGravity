import QG.Scalar.Dynamics.Radiation.Shifts.ShiftRows

/-! Dyadic incident columns with a square-summed graph price. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private leakageBand leakageBand_meas leakageBand_subset leakageBand_hasSum leakageBand_overlap
  leakageInputCap leakage_input_norm leakage_project from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftLeakage
open private shifted_projection_squares from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftSynthesis

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

def DyadicBudget (p : ℝ) (z : ℕ → completedHilbert.E) (P : ℝ) : Prop :=
  ∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ p * ‖z j‖)^2 ≤ P^2

variable {p P C : ℝ} {z y : ℕ → completedHilbert.E}

theorem DyadicBudget.bound (h : DyadicBudget p z P) (hp : 0 ≤ p) (hP : 0 ≤ P) (j : ℕ) :
    ‖z j‖ ≤ P := by
  have hs := h {j}
  rw [Finset.sum_singleton] at hs
  have hw := Real.one_le_rpow (r_one_le j) hp
  exact (le_mul_of_one_le_left (norm_nonneg _) hw).trans ((sq_le_sq₀ (by positivity) hP).mp hs)

theorem DyadicBudget.scale (h : DyadicBudget p z P) (_hC : 0 ≤ C)
    (hy : ∀ j, ‖y j‖ ≤ C * ‖z j‖) : DyadicBudget p y (C * P) := by
  intro I
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h I) (sq_nonneg C))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hr := Real.rpow_nonneg (zero_le_one.trans (r_one_le j)) p
  rw [← mul_pow, mul_left_comm C]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hy j) hr) 2

theorem DyadicBudget.lower (h : DyadicBudget p z P) (hy : ∀ j, ‖y j‖ ≤ ‖z j‖) :
    DyadicBudget p y P := by
  simpa only [one_mul] using h.scale zero_le_one (y := y) (by simpa only [one_mul] using hy)

/-- The spectral dyads reconstruct the incident column and retain its graph bound in square sum. -/
theorem incident_dyads {c : Constants} {p : ℝ} (hp : 0 ≤ p) {v y : completedHilbert.E}
    (hy : Graph ((base c).F.energy.power p) v y) :
    ∃ z : ℕ → completedHilbert.E, HasSum z v ∧ (∀ j, ShiftCap c (r j) (z j)) ∧
      ∀ I : Finset ℕ, ∑ j ∈ I, (r j ^ p * ‖z j‖)^2 ≤ ((2:ℝ)^p * ‖y‖)^2 := by
  let E := (base c).F.energy
  let B := leakageBand (leakageInputCap 0)
  let z (j : ℕ) := E.P (B j) v
  have hE : E.nonnegative := (elementaryBoundary c).free.positive
  have hSum : HasSum z v := leakageBand_hasSum E _ (fun e => by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (e+1) (by norm_num : (1:ℝ) < 2)
    exact ⟨j, by change e ≤ (2:ℝ)^j - 1 - 0; linarith⟩) v
  refine ⟨z, hSum, ?_, fun I => ?_⟩
  · intro j
    have hCap : leakageInputCap 0 j ≤ r j := by
      change (2:ℝ)^j - 1 - 0 ≤ (2:ℝ)^j
      linarith
    exact leakage_project E (leakageBand_meas _ j) measurableSet_Iic
      ((leakageBand_subset _ j).trans (Iic_subset_Iic.mpr hCap)) v
  · have hy' : Graph (E.mult fun e => powerSymbol p (0+e)) v y := by
      simp only [zero_add]
      exact hy
    have hDyad (j : ℕ) : r j ^ p * ‖z j‖ ≤ (2:ℝ)^p * ‖E.P (B j) y‖ :=
      leakage_input_norm E hE le_rfl hp hy' j
    have hSquares : ∑ j ∈ I, ‖E.P (B j) y‖^2 ≤ ‖y‖^2 := by
      have h := shifted_projection_squares E B (leakageBand_meas _) I
        (leakageBand_overlap _ I) y
      rw [one_mul] at h
      exact h
    calc
      _ ≤ ∑ j ∈ I, ((2:ℝ)^p * ‖E.P (B j) y‖)^2 := by
        refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ ?_ (hDyad j) 2
        exact mul_nonneg (Real.rpow_nonneg (by unfold r; positivity) _) (norm_nonneg _)
      _ = ((2:ℝ)^p)^2 * ∑ j ∈ I, ‖E.P (B j) y‖^2 := by
        simp only [mul_pow, Finset.mul_sum]
      _ ≤ ((2:ℝ)^p)^2 * ‖y‖^2 := mul_le_mul_of_nonneg_left hSquares (sq_nonneg _)
      _ = _ := (mul_pow ..).symm

end QG.Scalar.Dynamics.Radiation.ShiftRows
