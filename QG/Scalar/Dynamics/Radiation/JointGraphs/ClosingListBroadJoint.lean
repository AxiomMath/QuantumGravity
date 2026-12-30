import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadApprox
import QG.Scalar.Integration.Calibration.CalibrationCountPower
import QG.Scalar.Scattering.Collision.Generators.CoreDense
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
import QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow

/-! Joint energy and number core approximation for broad input sequences. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Recognition QG.Spectral
open QG.Scalar.Scattering.RadialRegistration (base)
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense
open private reached_wait_capped_power
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
open private number_nonnegative from QG.Scalar.Geometry.CalibrationNative.PhysicalNumberWindow

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- One finite occupation projection per column preserves the incident bounds
and approximates the original column to every fixed inverse power. -/
theorem BroadInputs.joint {c : Constants} {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}
    (hL : Tendsto L atTop atTop) (h : BroadInputs (base c) L R D v) :
    ∃ u : ℕ → movingEnergyCore (completedSectors.fock c.hbar).energy,
      BroadInputs (base c) L R D (fun n => (u n).1) ∧
      (∀ n, ∃ k, finiteCount (base c) k (u n).1) ∧
      (∀ n m : ℕ, (u n).1 ∈ ((base c).F.number.power m).domain) ∧
      ∀ p > (0 : ℝ), ∀ᶠ n in atTop, ‖v n - (u n).1‖ ≤ (L n)^(-p) * D n := by
  classical
  obtain ⟨w, hw, hApprox⟩ := h.core hL
  let F := completedSectors.fock c.hbar
  let P (k : ℕ) := F.number.P (Iic (k : ℝ))
  let ε (n : ℕ) := (L n)^(-(n : ℝ)) * D n
  have hCut (n : ℕ) :
      ∃ k : ℕ, 0 < ε n → ‖(w n).1 - P k (w n).1‖ ≤ ε n := by
    by_cases hε : 0 < ε n
    · obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp
        (spectrum_Iic_tendsto F.number (w n).1) (ε n) hε).exists
      refine ⟨k, fun _ => ?_⟩
      rw [← dist_eq_norm, dist_comm]
      exact hk.le
    · exact ⟨0, fun hε' => (hε hε').elim⟩
  choose k hk using hCut
  have hContract (j : ℕ) (x : completedHilbert.E) : ‖P j x‖ ≤ ‖x‖ :=
    (fromSpectral F.number).contract measurableSet_Iic x
  let u (n : ℕ) : movingEnergyCore F.energy :=
    ⟨P (k n) (w n).1, (Submodule.mem_iInf _).mpr fun m =>
      (QG.Scalar.Integration.fockNumber_project_energyPowerGraph F measurableSet_Iic
        (movingCorePower_graph F.energy m (w n))).1⟩
  have hCount (n : ℕ) : finiteCount (base c) (k n) (u n).1 := by
    change (P (k n) * P (k n)) (w n).1 = P (k n) (w n).1
    dsimp only [P]
    rw [← F.number.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
  refine ⟨u, ⟨?_, ?_⟩, fun n => ⟨k n, hCount n⟩, ?_, ?_⟩
  · exact hw.1.mono fun n ⟨hR, hRmax, hNorm⟩ =>
      ⟨hR, hRmax, (hContract (k n) (w n).1).trans hNorm⟩
  · intro m
    refine (hw.2 m).mono fun n ⟨z, hz, hNorm⟩ => ⟨P (k n) z, ?_, ?_⟩
    · exact QG.Scalar.Integration.fockNumber_project_energyPowerGraph F measurableSet_Iic hz
    · exact (hContract (k n) z).trans hNorm
  · intro n m
    obtain ⟨z, hz, _⟩ := reached_wait_capped_power F.number (number_nonnegative F)
      (Nat.cast_nonneg (k n)) (Nat.cast_nonneg m) (hCount n)
    exact hz.1
  · intro p hp
    obtain ⟨j, hj⟩ := exists_nat_ge (p + 1)
    filter_upwards [hL.eventually_ge_atTop 2, hw.1, hApprox (p + 1) (by linarith),
      eventually_ge_atTop j] with n hLarge hInput hFirst hIndex
    have hOne : 1 ≤ L n := (by norm_num : (1 : ℝ) ≤ 2).trans hLarge
    have hPos : 0 < L n := zero_lt_one.trans_le hOne
    have hD : 0 ≤ D n := (norm_nonneg _).trans hInput.2.2
    have hSecond : ‖(w n).1 - (u n).1‖ ≤ ε n := by
      rcases hD.eq_or_lt with hZero | hBudget
      · have hwZero : (w n).1 = 0 :=
          norm_eq_zero.mp (le_antisymm (hInput.2.2.trans_eq hZero.symm) (norm_nonneg _))
        change ‖(w n).1 - P (k n) (w n).1‖ ≤ ε n
        simp only [hwZero, map_zero, sub_self, norm_zero, ε, ← hZero, mul_zero]
        exact le_rfl
      · exact hk n (mul_pos (Real.rpow_pos_of_pos hPos _) hBudget)
    have hExponent : -(n : ℝ) ≤ -(p + 1) := neg_le_neg (hj.trans (by exact_mod_cast hIndex))
    calc
      _ ≤ ‖v n - (w n).1‖ + ‖(w n).1 - (u n).1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (L n)^(-(p + 1)) * D n + (L n)^(-(p + 1)) * D n :=
        add_le_add hFirst (hSecond.trans
          (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hOne hExponent) hD))
      _ = (2 * (L n)^(-(p + 1))) * D n := by ring
      _ ≤ (L n * (L n)^(-(p + 1))) * D n :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hLarge (Real.rpow_nonneg hPos.le _)) hD
      _ = (L n)^(-p) * D n := by
        nth_rw 1 [← Real.rpow_one (L n)]
        rw [← Real.rpow_add hPos]
        congr 2
        ring

end QG.Scalar.Dynamics.Radiation
