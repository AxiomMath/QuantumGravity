import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationDevice
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicPower
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftFlow

/-! The calibration colour generator on the full order-eighteen free-energy graph. -/

noncomputable section

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Recognition Scattering QG.Spectral
open Canonical.RadialDelay (Windows)
open Scattering.ParticleCalibration (Calibration Table)
open Scattering.RadialRegistration (base)
open private cubic_power_dyad_capped cubic_power_dyad_norm cubic_power_dyad_price cubic_power_dyad_sum
  from QG.Scalar.Fields.Newton.Cubic.NewtonCubicPower
open private rareReturn_graph_tsum from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftFlow

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- The degree-sixteen calibration bound extends to the full colour generator
on the order-eighteen free-energy domain. -/
theorem orbit_calibration_graph {c : Constants} {W : Windows} {start D : ℝ}
    {first : ℕ} {F : Table c} (cal : Calibration c W start D first F) (i : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {v y : completedHilbert.E}, Graph ((base c).F.energy.power 18) v y →
      ∃ z, Graph (cal.colour i).spectrum.operator v z ∧ ‖z‖ ≤ C*‖y‖ := by
  let K : ℝ := 2^18 * 2^16 * 4096
  refine ⟨K / (1-1/4), by positivity, ?_⟩
  intro v y hy
  let E := (base c).F.energy
  have hE : E.nonnegative := (completedSectors.energyScale c.quantum).nonnegative
  let band (j : ℕ) := E.P (responseIncidentDyad j) v
  have hBand (j : ℕ) : boundedEnergy (base c) ((2 : ℝ)^j) (band j) :=
    cubic_power_dyad_capped E j v
  choose z hGraph hBound using fun j => cal.generator i ((2 : ℝ)^j) (by positivity) (band j) (hBand j)
  have hCost (j : ℕ) : ‖z j‖ ≤ (K*‖y‖) * (1/4 : ℝ)^j := by
    have hNorm : ‖band j‖ ≤ ((2 : ℝ)^18 / ((2 : ℝ)^j)^18) * ‖y‖ :=
      cubic_power_dyad_norm E hE j 18 hy
    calc
      _ ≤ 4096 * (1+(2 : ℝ)^j)^16 * (((2 : ℝ)^18 / ((2 : ℝ)^j)^18) * ‖y‖) :=
        (hBound j).trans (mul_le_mul_of_nonneg_left hNorm (by positivity))
      _ ≤ _ := by
        simpa only [K, Nat.zero_add, Nat.reduceAdd, pow_zero, one_mul, mul_one] using
          cubic_power_dyad_price 0 16 j (d := 1) le_rfl
            (by norm_num : (0 : ℝ) ≤ 4096) (norm_nonneg y)
  have hQuarter₀ : (0 : ℝ) ≤ 1/4 := by norm_num
  have hQuarter₁ : (1/4 : ℝ) < 1 := by norm_num
  have hSeries := (summable_geometric_of_lt_one hQuarter₀ hQuarter₁).mul_left (K*‖y‖)
  have hNorm : Summable (fun j => ‖z j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hCost hSeries
  have hClosed : (cal.colour i).spectrum.operator.IsClosed :=
    multClosed _ Complex.continuous_ofReal.measurable
  have hInput : HasSum band v := cubic_power_dyad_sum E v
  refine ⟨∑' j, z j, ?_, ?_⟩
  · have hSumGraph := rareReturn_graph_tsum hClosed hInput.summable hNorm.of_norm hGraph
    rwa [hInput.tsum_eq] at hSumGraph
  · refine (norm_tsum_le_tsum_norm hNorm).trans ((hNorm.tsum_le_tsum hCost hSeries).trans_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one hQuarter₀ hQuarter₁, div_eq_mul_inv]
    ring

end QG.Scalar.Dynamics.Einstein
