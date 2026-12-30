import QG.Scalar.Dynamics.Einstein.Transport.OrbitLowerBand
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJointInputs

/-! A uniform coherent square gap gives the upper calibration cut. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation
open Scattering.RadialRegistration (base)
open private orbit_square_event from QG.Scalar.Dynamics.Einstein.Transport.OrbitLowerBand

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

/-- A coherent centre below one quarter of the physical square cap gives
rapid approximation by a column supported under the full cap. -/
theorem orbit_calibration_square {c : Constants} {L : ℕ → ℝ}
    {v : ℕ → completedHilbert.E} {x : ℕ → Amp} {D : ℝ}
    (hL : Tendsto L atTop atTop) (hx : BroadEntry c L (fun _ => 1) x)
    (hv : JointColumn (completedSectors.jointEnergy c.hbar 1) L v) (hD : 0 < D)
    (hG : ∀ᶠ n in atTop, c.hbar^2 * responseCoherentSquareCenter (toAmp c (toEnergy c (x n))) ≤ D^2/4)
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let u : completedHilbert.E :=
        pulseLabFrame (base c) completedSectors (L n) (broadFrameLabel c L x n) (v n)
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ (L n)^(-p) ∧
        ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m z k ≠ 0 →
          (∑ i, (c.hbar*‖k i‖)^2) ≤ D^2 := by
  let J := (D/c.hbar)^2
  have hh : 0 < c.hbar := c.quantum
  have hJ : 0 < J := pow_pos (div_pos hD hh) 2
  have hUnits : c.hbar^2 * J = D^2 := by
    dsimp only [J]
    rw [div_pow, mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hh.ne')]
  have hFloor : ∀ᶠ n in atTop, L n^(-3/20 : ℝ) ≤ J/2 := by
    simpa only [neg_div, Function.comp_apply] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3/20)).comp hL).eventually_le_const
        (half_pos hJ))
  have hp₁ : 0 < p+1 := add_pos hp one_pos
  filter_upwards [orbit_square_event hL hx (broad_joint_inputs c hL hv) hp₁,
    hG, hFloor, hL.eventually_gt_atTop 0] with n hCut hCenter hGapFloor hl
  intro u
  let a := responseCoherentSquareCenter (toAmp c (toEnergy c (x n)))
  have ha : a ≤ J/4 := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hh)).mp
    calc
      c.hbar^2 * a ≤ D^2/4 := hCenter
      _ = (c.hbar^2 * J)/4 := by rw [hUnits]
      _ = c.hbar^2 * (J/4) := by ring
  have hGap : ∀ e ∈ (Iic J)ᶜ, J/2 ≤ |e-a| := by
    intro e he
    have he' : J ≤ e := (lt_of_not_ge (show ¬ e ≤ J from he)).le
    rw [abs_of_nonneg (by linarith only [he', ha, hJ])]
    linarith only [he', ha, hJ]
  obtain ⟨z, hz, hSupport⟩ := hCut measurableSet_Iic hGapFloor hGap
  refine ⟨z, hz.trans_eq ?_, fun m => ?_⟩
  · rw [← Real.rpow_add_one hl.ne', show -(p+1)+1 = -p by ring]
  · filter_upwards [hSupport m] with k hk hNonzero
    calc
      _ = c.hbar^2 * responseSquareObservable.value m k := by
        simp only [mul_pow, responseSquareObservable, Finset.mul_sum]
      _ ≤ c.hbar^2 * J := mul_le_mul_of_nonneg_left (mem_Iic.mp (hk hNonzero)) (sq_nonneg _)
      _ = _ := hUnits

end QG.Scalar.Dynamics.Einstein
