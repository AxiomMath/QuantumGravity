import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadVelocity
import QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

/-! Weighted admissibility and frequency support of the finite middle velocity. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open QG.Scalar.Integration.RegisteredSplitting (ramp profile profile_edges)
open private amplitude_sum from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The middle velocity from the finite family of cubic shells. -/
def middleSpeed {N : ℕ} {c : Constants} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (I : Finset ℕ) {L : ℝ} (hL : 1 ≤ L) {f : Amp} (hf : Amplitude f) : Amp :=
  ∑ i ∈ I, newtonCubicVelocity C w i hL hf

private theorem middle_velocity_ae_zero {N : ℕ} {c : Constants}
    (C : WickVertexCubeFamily N) (w : SplittingWindows N c) (i : ℕ)
    {L : ℝ} (hL : 1 ≤ L) {f : Amp} (hf : Amplitude f) :
    ∀ᵐ k ∂volume, 6*L < ‖k‖ → newtonCubicVelocity C w i hL hf k = 0 := by
  let R := idealColourCutRadius w i
  have hL₀ := zero_lt_one.trans_le hL
  let hX := dilate_valid hL₀ (line_valid hf L)
  have hLocal := (idealColourVelocity_shell_local C (ramp c) (profile c)
    (profile_edges c).1 (profile_edges c).2 w completedSectors i (newtonCubicContact C w i)
    (newton_cubic_contacts C w i) hX).1
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3)
    (inv_ne_zero hL₀.ne')).ae hLocal] with k hk hLarge
  have hOut : L⁻¹ • k ∉ idealColourLocalRegion w i := by
    intro hIn
    have hUpper : ‖L⁻¹ • k‖ ≤ 6/R := (show ‖L⁻¹ • k‖ ∈ Icc _ (6/R) from hIn).2
    apply (not_le_of_gt hLarge)
    calc
      ‖k‖ = L * ‖L⁻¹ • k‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL₀.le),
          ← mul_assoc, mul_inv_cancel₀ hL₀.ne', one_mul]
      _ ≤ L * (6/R) := mul_le_mul_of_nonneg_left hUpper hL₀.le
      _ ≤ L * 6 := mul_le_mul_of_nonneg_left
        (div_le_self (by norm_num) (idealColourCut_radius_one w i)) hL₀.le
      _ = 6*L := mul_comm _ _
  have hZero : idealColourVelocity completedSectors c (newtonCubicBlock C w i) hX (L⁻¹ • k) = 0 :=
    hk hOut
  funext a
  change _ * idealColourVelocity completedSectors c (newtonCubicBlock C w i) hX (L⁻¹ • k) a = 0
  rw [hZero, Pi.zero_apply, mul_zero]

/-- Every weighted middle velocity is admissible, and its comoving
frequency support is contained almost everywhere in the ball of radius (6L). -/
theorem middle_support {N : ℕ} {c : Constants} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (I : Finset ℕ) {L : ℝ} (hL : 1 ≤ L) {f : Amp} (hf : Amplitude f) :
    let g := middleSpeed C w I hL hf
    Amplitude g ∧ (∀ m, Amplitude (weightAmp (labelWeight m) g)) ∧
      ∀ᵐ k ∂volume, 6*L < ‖k‖ → g k = 0 := by
  intro g
  let v (i : ℕ) := newtonCubicVelocity C w i hL hf
  obtain ⟨_, _, hWeight⟩ := broad_velocity_weight C w
  refine ⟨amplitude_sum v I (fun i _ => (hWeight hL i 0 hf).1), ?_, ?_⟩
  · intro m
    have hg : weightAmp (labelWeight m) g = ∑ i ∈ I, weightAmp (labelWeight m) (v i) := by
      change weightAmp (labelWeight m) (∑ i ∈ I, v i) = _
      funext k
      simp only [weightAmp, Finset.sum_apply, Finset.smul_sum]
    rw [hg]
    exact amplitude_sum _ I (fun i _ => (hWeight hL i m hf).2.1)
  · filter_upwards [(Finset.eventually_all I).mpr fun i _ => middle_velocity_ae_zero C w i hL hf]
      with k hk hLarge
    change (∑ i ∈ I, v i) k = 0
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero (fun i hi => hk i hi hLarge)

end QG.Scalar.Dynamics.Einstein
