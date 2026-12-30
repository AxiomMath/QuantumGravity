import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleColumn
import QG.Scalar.Dynamics.Radiation.Profiles.SharpBroadCore
import QG.Scalar.Integration.Calibration.CalibrationCountPower
import QG.Scalar.Scattering.Collision.Generators.CoreDense

/-! Simultaneous energy and particle-count approximation of response columns. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Scattering (collisionCore_project_mem collisionCore_project_tendsto)
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Dynamics.Radiation (broad_core_cut)

set_option autoImplicit false

/-- A simultaneous energy and number cut preserves every graph price.
One choice of cut at each scale gives every fixed inverse-power rate. -/
theorem ScaleColumn.joint {c : Constants} {s : ResponseScale} {v : ℕ → completedHilbert.E}
    (h : ScaleColumn (base c).F.energy s 1 v) :
    ∃ u : ℕ → movingEnergyCore (completedSectors.fock c.hbar).energy,
      ScaleColumn (base c).F.energy s 1 (fun n => (u n).1) ∧
      (∀ n, ∃ k, finiteCount (base c) k (u n).1) ∧
      ∀ p > (0 : ℝ), ∀ᶠ n in atTop, ‖v n - (u n).1‖ ≤ (s.L n)^(-p) := by
  let F := completedSectors.fock c.hbar
  let P (k : ℕ) := F.number.P (Iic (k : ℝ))
  let cut (k : ℕ) (w : completedHilbert.E) := F.energy.P (Iic (k : ℝ)) (P k w)
  let ε (n : ℕ) := (max 1 (s.L n))^(-(n : ℝ))
  have hCut (n : ℕ) : ∃ k : ℕ, ‖v n - cut k (v n)‖ ≤ ε n := by
    have hε : 0 < ε n := Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _
    have hT : Tendsto (fun k => cut k (v n)) atTop (𝓝 (v n)) :=
      collisionCore_project_tendsto (base c) (v n)
    obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hT (ε n) hε).exists
    exact ⟨k, by rw [← dist_eq_norm, dist_comm]; exact hk.le⟩
  choose k hk using hCut
  choose u hu _ huGraph using fun n => broad_core_cut c (T := (k n : ℝ)) (P (k n) (v n))
  have hEq (n : ℕ) : (u n).1 = cut (k n) (v n) := hu n
  refine ⟨u, ⟨h.1, ?_⟩, ?_, ?_⟩
  · intro m η hη
    obtain ⟨C, hC, hGraph⟩ := h.2 m η hη
    refine ⟨C, hC, hGraph.mono fun n hn j hj => ?_⟩
    obtain ⟨z, hz, hzN⟩ := hn j hj
    exact huGraph n j ⟨P (k n) z, QG.Scalar.Integration.fockNumber_project_energyPowerGraph F measurableSet_Iic hz,
      ((fromSpectral F.number).contract measurableSet_Iic z).trans hzN⟩
  · intro n
    rw [hEq n]
    obtain ⟨j, _, _, hj⟩ := collisionCore_project_mem (base c) (k n) (k n : ℝ) (v n)
    exact ⟨j, hj⟩
  · intro p _
    obtain ⟨N, hN⟩ := exists_nat_ge p
    filter_upwards [s.large.eventually_ge_atTop 1, eventually_ge_atTop N] with n hl hIndex
    rw [hEq n]
    refine (hk n).trans ?_
    dsimp only [ε]
    rw [max_eq_right hl]
    exact Real.rpow_le_rpow_of_exponent_le hl (neg_le_neg (hN.trans (by exact_mod_cast hIndex)))

end QG.Scalar.Fields
