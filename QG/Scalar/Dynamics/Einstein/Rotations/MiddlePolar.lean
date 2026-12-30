import QG.Scalar.Dynamics.Einstein.Rotations.MiddlePolarSpeed
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleShellPrice
import QG.Scalar.Dynamics.Radiation.JointGraphs.ClosingListBroadCenter
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity

/-! `sp:II:dy:charge-fit`. An unrestricted shell has a mixed two-weight bilinear estimate.
Keep the output order on one incident leg and use two orders on the other at high
frequencies. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_spec profile_edges Scheduled)
open Canonical.RadialDelay (Windows)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

variable {c : Constants} {N j₀ : ℕ} {W : Windows}

open private broad_velocity_annular_weight from QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadVelocity
open private weightAmp_budget labelWeight_nonneg from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial

private theorem middle_center (w : SplittingWindows N c) (i m : ℕ) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (hw : Amplitude (weightAmp (labelWeight m) f)) :
    let R := idealColourCutRadius w i
    let u := wickVertexDyadicStageLength (w.J i)
    let x := normAmp (idealColourLocalCenter w i (dilate L (L • f)))
    let F := normAmp (weightAmp (labelWeight m) f)
    (1+6*L/R)^m*x ≤ L*(144*u)^m*F ∧ x ≤ L*(6*L/R)^(3/4:ℝ)*F := by
  intro R u x F
  have hR : 0 < R := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 0 < u := zero_lt_one.trans_le (idealColourCut_stage w i).1
  have hDom (k : Space3) : |(1+‖k‖)^m| ≤ 1 * |labelWeight m k| := by
    rw [abs_of_nonneg (by positivity : 0 ≤ (1+‖k‖)^m),one_mul,
      abs_of_nonneg (labelWeight_nonneg m k)]
    exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity))
  obtain ⟨hp,hNorm⟩ := weightAmp_budget hf (by fun_prop : Measurable (fun k : Space3 =>
    (1+‖k‖)^m)) hw zero_le_one hDom
  rw [one_mul] at hNorm
  obtain ⟨h₀,hLow⟩ := QG.Scalar.Laboratory.newton_lower_label (Nat.zero_le m) hf hw
  exact ⟨(broad_center_cut w i m hL hf hp).trans
    (mul_le_mul_of_nonneg_left hNorm (by positivity)),
    (newton_cubic_local_center w i hL hf h₀).trans
    (mul_le_mul_of_nonneg_left hLow (by positivity))⟩

theorem middle_polar (C : WickVertexCubeFamily N) (w : SplittingWindows N c) (m : ℕ) :
    ∃ K ≥ (0:ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) (i : ℕ)
      {f g : Amp} (hf : Amplitude f) (hg : Amplitude g),
      Amplitude (weightAmp (labelWeight m) f) → Amplitude (weightAmp (labelWeight 2) g) →
      let R := idealColourCutRadius w i
      let u := wickVertexDyadicStageLength (w.J i)
      let v := weightAmp (labelWeight m) (middlePolar C w i hL hf hg)
      Amplitude v ∧ normAmp v ≤ K*u^(125+m)*min (L/R) (R/L)*L*
        normAmp (weightAmp (labelWeight m) f)*normAmp (weightAmp (labelWeight 2) g) := by
  obtain ⟨K,hK,price⟩ := idealColourVelocityPolar_shell_norm C (ramp c) (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2 w completedSectors
  obtain ⟨D,hD,step⟩ := middle_shell_price m hK
  refine ⟨D,hD,?_⟩
  intro L hL i f g hf hg hw hw' R u v
  have hl := zero_lt_one.trans_le hL
  have hR : 0 < R := zero_lt_one.trans_le (idealColourCut_radius_one w i)
  have hu : 1 ≤ u := (idealColourCut_stage w i).1
  let hX := dilate_valid hl (line_valid hf L)
  let hY := dilate_valid hl (line_valid hg L)
  have hs := (idealColourVelocityPolar_shell_local C (ramp c) (profile c)
    (profile_edges c).1 (profile_edges c).2 w completedSectors i (newtonCubicContact C w i)
    (newton_cubic_contacts C w i) hX hY).1
  obtain ⟨_,hv,hPrice⟩ := broad_velocity_annular_weight w i m hl
    (idealColourVelocityPolar_amplitude completedSectors c (newtonCubicBlock C w i) hX hY) hs
  have hNorm := price i (newtonCubicContact C w i) (newton_cubic_contacts C w i) hX hY
  obtain ⟨hx,hx'⟩ := middle_center w i m hl hf hw
  obtain ⟨hy,hy'⟩ := middle_center w i 2 hl hg hw'
  have hWeight : 0 ≤ (1+6*L/R)^m*(2+24*u*(R/L)) := by positivity
  exact ⟨hv,hPrice.trans ((mul_le_mul_of_nonneg_left hNorm hWeight).trans
    (step hl hR hu (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hx hy hx' hy'))⟩

end QG.Scalar.Dynamics.Einstein
