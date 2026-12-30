import QG.Scalar.Fields.Transfers.MovingEnergyDilation
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadComovingBand
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock

/-! The comoving broad band transported to the laboratory energy scale. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open private softLabel_size from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- After the physical dilation the broad input is rapidly approximated in
norm by a column supported on the closed band about its laboratory centre. -/
theorem BroadInputs.lab_band {c : Constants} {L R D : ℕ → ℝ} {v : ℕ → completedHilbert.E}
    {y : ℕ → Amp} (hL : Tendsto L atTop atTop) (hy : BroadLabels c L y)
    (h : BroadInputs (base c) L R D v) {p : ℝ} (hp : 0 < p) :
    ∀ᶠ n in atTop,
      let u : completedHilbert.E := pulseLabFrame (base c) completedSectors (L n) (L n • toAmp c (y n)) (v n)
      let d := L n * xNorm 0 (y n)^2
      ∃ z : completedHilbert.E, ‖u-z‖ ≤ L n^(-p)*D n ∧ ‖z‖ ≤ D n ∧
        (base c).F.energy.P (Icc (d-(L n)^(9/10:ℝ)) (d+(L n)^(9/10:ℝ))) z = z := by
  filter_upwards [h.comoving_band hL hy hp, hy.smooth, hL.eventually_gt_atTop 0]
    with n hBand hSmooth hl
  intro u d
  let l := L n
  have hl₀ : 0 < l := hl
  let g := l • toAmp c (y n)
  let a := (pairAmp g (weightAmp (fun k => c.hbar * ‖k‖) g)).re
  let E := (completedSectors.fock c.hbar).energy
  let V := completedSectors.scaling l
  obtain ⟨w, hClose, hNorm, hFixed⟩ := hBand (U := univ) MeasurableSet.univ
  simp only [indicator_univ] at hClose hFixed
  change E.P (Icc (a-l^(19/10:ℝ)) (a+l^(19/10:ℝ))) w = w at hFixed
  refine ⟨V w, ?_, ?_, ?_⟩
  · change ‖V (completedSectors.displacement g (v n)) - V w‖ ≤ _
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    exact hClose
  · rwa [LinearIsometryEquiv.norm_map]
  · have hCentre : a = l^2 * xNorm 0 (y n)^2 := by
      have hSize := softLabel_size c hSmooth.1 hl.le
      change 1 + a = 1 + l^2 * normAmp (y n)^2 at hSize
      rw [xNorm_zero_eq_normAmp]
      exact add_left_cancel hSize
    have hCentreMul : d * l = a := by
      rw [hCentre]
      dsimp only [d, l]
      ring
    have hWidth : l^(9/10:ℝ) * l = l^(19/10:ℝ) := by
      rw [← Real.rpow_add_one hl₀.ne']
      norm_num
    have hLo : (d-l^(9/10:ℝ)) * l = a-l^(19/10:ℝ) := by rw [sub_mul, hCentreMul, hWidth]
    have hHi : (d+l^(9/10:ℝ)) * l = a+l^(19/10:ℝ) := by rw [add_mul, hCentreMul, hWidth]
    let J := Icc (d-l^(9/10:ℝ)) (d+l^(9/10:ℝ))
    have hJ : MeasurableSet J := measurableSet_Icc
    have hSymbol : (fun t : ℝ => ind J (t/l)) = ind (Icc (a-l^(19/10:ℝ)) (a+l^(19/10:ℝ))) := by
      funext t
      simp only [J, ind, indicator, mem_Icc, le_div_iff₀ hl₀, div_le_iff₀ hl₀, Pi.one_apply, hLo, hHi]
    have hGate := moving_free_energy_gate_dilation c completedSectors hl (indBB hJ) w
    change E.bounded (ind J) (V w) = V (E.bounded (fun t => ind J (t/l)) w) at hGate
    rw [hSymbol, boundedInd E hJ, boundedInd E measurableSet_Icc, hFixed] at hGate
    exact hGate

end QG.Scalar.Dynamics.Radiation
