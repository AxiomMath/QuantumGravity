import QG.Scalar.Fields.Newton.Cubic.NewtonCubicShell
import QG.Scalar.Integration.Calibration.CalibrationCountPower
import QG.Scalar.Scattering.Collision.Generators.CoreDense
import Mathlib.Analysis.Normed.Group.Tannery

/-! Removal of the occupation projection in the retained pure cubic series. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral Fields
open Scattering (SplittingWindows)
open Scattering.RadialRegistration (base)
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

/-- Summable shell weights allow removal of the occupation cutoff on the
intersection of the ideal energy domain and the order-three number graph. -/
theorem broad_pure_limit {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c)
    (hSum : Summable (fun i => wickVertexDyadicStageLength (w.J i)^122 *
      (idealColourCutRadius w i)⁻¹)) :
    let M (n : ℕ) := (base c).F.number.P (Iic (n : ℝ))
    ∀ V : ℕ → ℕ → Op completedHilbert,
      (∀ n i (v : completedHilbert.E) (h : M n v ∈ (idealColourEnergyPower completedSectors c).domain),
        V n i v = newtonCubicShell C w i ⟨M n v, h⟩) →
      ∀ (keep : ℕ → Prop) [DecidablePred keep]
        (v : (idealColourEnergyPower completedSectors c).domain) {z},
          Graph ((base c).F.number.power 3) v.1 z →
          Summable (fun i => if keep i then newtonCubicShell C w i v else 0) ∧
          Tendsto (fun n => ∑' i, if keep i then V n i v.1 else 0) atTop
            (𝓝 (∑' i, if keep i then newtonCubicShell C w i v else 0)) := by
  intro M V hV keep _ v z hz
  let F := completedSectors.fock c.hbar
  have hvEnergy : Graph (F.energy.power 253) v.1 (idealColourEnergyPower completedSectors c v) :=
    ⟨v.property, rfl⟩
  let u (n : ℕ) : (idealColourEnergyPower completedSectors c).domain :=
    ⟨M n v.1, (QG.Scalar.Integration.fockNumber_project_energyPowerGraph F
      (measurableSet_Iic (a := (n : ℝ))) hvEnergy).1⟩
  have hu (n : ℕ) : Graph ((base c).F.number.power 3) (u n).1 (M n z) :=
    projectionGraph (measurableSet_Iic (a := (n : ℝ))) (powerMeas 3) hz
  have hResidual (n : ℕ) :
      Graph ((base c).F.number.power 3) (v - u n).1 (z - M n z) :=
    graphSub hz (hu n)
  have hCut (n i : ℕ) : V n i v.1 = newtonCubicShell C w i (u n) :=
    hV n i v.1 (u n).property
  have hM : Tendsto (fun n => M n z) atTop (𝓝 z) :=
    spectrum_Iic_tendsto (base c).F.number z
  have hTail : Tendsto (fun n => ‖z - M n z‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((tendsto_const_nhds (x := z)).sub hM).norm
  obtain ⟨K, hK, hBound⟩ := newton_cubic_number C w
  let a (i : ℕ) := K * (wickVertexDyadicStageLength (w.J i)^122 * (idealColourCutRadius w i)⁻¹)
  have ha (i : ℕ) : 0 ≤ a i :=
    mul_nonneg hK (mul_nonneg (pow_nonneg (zero_le_one.trans (idealColourCut_stage w i).1) _)
      (inv_nonneg.mpr (zero_le_one.trans (idealColourCut_radius_one w i))))
  have hMajor : Summable (fun i => a i * ‖z‖) := (hSum.mul_left K).mul_right ‖z‖
  refine ⟨Summable.of_norm_bounded hMajor ?_, ?_⟩
  · intro i
    by_cases hi : keep i
    · rw [ite_eq_left hi]
      simpa only [a, mul_assoc] using! hBound i v hz
    · rw [ite_eq_right hi, norm_zero]
      exact mul_nonneg (ha i) (norm_nonneg _)
  apply tendsto_tsum_of_dominated_convergence hMajor
  · intro i
    by_cases hi : keep i
    · simp only [ite_eq_left hi]
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (g := fun n => a i * ‖z - M n z‖) (fun _ => dist_nonneg) (fun n => ?_) ?_
      · rw [hCut, dist_comm, dist_eq_norm, ← map_sub]
        simpa only [a, mul_assoc] using! hBound i (v - u n) (hResidual n)
      · simpa only [mul_zero] using hTail.const_mul (a i)
    · simp only [ite_eq_right hi]
      exact tendsto_const_nhds
  · refine Eventually.of_forall fun n i => ?_
    by_cases hi : keep i
    · rw [ite_eq_left hi, hCut]
      have hPrice : ‖newtonCubicShell C w i (u n)‖ ≤ a i * ‖M n z‖ := by
        simpa only [a, mul_assoc] using! hBound i (u n) (hu n)
      exact hPrice.trans (mul_le_mul_of_nonneg_left
        ((fromSpectral (base c).F.number).contract measurableSet_Iic z) (ha i))
    · rw [ite_eq_right hi, norm_zero]
      exact mul_nonneg (ha i) (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
