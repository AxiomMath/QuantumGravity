import QG.Scalar.Fields.Newton.Cubic.NewtonCenterIdentity
import QG.Scalar.Fields.Reconstruction.ReconstructRank
import QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes

/-! The imaginary energy pairing of the fitted Newton centre change. -/

noncomputable section

open Filter
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields
open private correction_inner from QG.Scalar.Fields.Operators.Centres
open private newton_drift_eq_correction from QG.Scalar.Fields.Newton.Cubic.NewtonCenterIdentity
open private dilate_congr_amp dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private shiftAmp_dilate from QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
open private annular_toEnergy pair_toEnergy_left from QG.Scalar.Laboratory.Newton.Probes.NewtonHitModes
open private annular_xWeight from QG.Scalar.Fields.Reconstruction.ReconstructRank
open private pair_move_weight from QG.Scalar.Fields.Probes.Moments.ResponseEnergyModeParseval

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- An annular test remains a square-integrable screen amplitude after
applying the energy multiplier and the second weight. -/
theorem newton_shear_annular_energy (c : Constants) {g : Amp} (hg : Annular g) :
    Amplitude (xWeight 2 (toEnergy c g)) :=
  (annular_xWeight (annular_toEnergy c hg) 2).1

/-- The second weighted imaginary pairing of the centre change equals
the installed shear evaluated on two dilated inputs and a dilated test. -/
theorem newton_shear_pair {c : Constants} (A : Shear c) {L : ℝ} (hL : 0 < L)
    {f g : Amp} (hf : Amplitude f) (hg : Annular g) :
    let x := responseLargeKickCenterLabel A hL f
    let U := dilationFrame hL
    let u := U (shift f)
    2 * (pairAmp (xWeight 2 (toEnergy c x)) g).im -
        2 * (pairAmp (xWeight 2 (toEnergy c f)) g).im =
      (3 / c.hbar) * (L * A.A u u (U (shift (xWeight 2 (toEnergy c g))))) := by
  intro x U u
  let b := xWeight 2 (toEnergy c g)
  let w := shift b
  let d := (A.form (shift (dilate L f))).drift (-1 / c.hbar)
  let q := U.symm d
  let p : ℝ := L ^ (2 : ℕ)
  have hb : Amplitude b := newton_shear_annular_energy c hg
  have hDilated := dilate_valid hL hf
  have hu : u = shift (dilate L f) := by
    apply Subtype.ext
    apply frameRep_ext
    refine (dilationFrame_rep hL (shift f)).trans ?_
    exact (dilate_congr_amp hL (shift_rep hf)).trans
      ((EventuallyEq.of_eq (shiftAmp_dilate L f).symm).trans (shift_rep hDilated).symm)
  have hDrift : (A.form (shift (dilate L (L • f)))).drift (-1 / c.hbar) = p • d := by
    rw [show L • f = (L : ℂ) • f by rfl, dilate_smul_amp]
    exact A.wick_drift_smul hDilated L _
  have hCenter : x = f + ((L⁻¹ : ℝ) : ℂ) • configuration (p • q) := by
    dsimp only [x, responseLargeKickCenterLabel]
    rw [hDrift, map_smul, Complex.ofReal_inv]
  have hMove (z : Amp) : pairAmp (xWeight 2 (toEnergy c z)) g = pairAmp z b := by
    have hComm : xWeight 2 (toEnergy c z) = toEnergy c (xWeight 2 z) := by
      funext k
      exact smul_comm (bracket k ^ 2) (Real.sqrt (c.hbar * ‖k‖)) (z k)
    rw [hComm, pair_toEnergy_left]
    exact pair_move_weight (fun k => bracket k ^ 2) z (toEnergy c g)
  have hInner : ⟪d,U w⟫_ℝ = (3 / c.hbar) * A.A u u (U w) := by
    dsimp only [d]
    rw [newton_drift_eq_correction, correction_inner, ← hu]
  rw [hMove, hMove, hCenter, pair_add_left hf (amplitude_smul _ (config_valid _)) hb]
  simp only [pair_smul_left, Complex.conj_ofReal, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  calc
    _ = L⁻¹ * ⟪(p • q : realFrameSpace),w⟫_ℝ := by
      rw [Boson.shift_inner _ hb]
      ring
    _ = L⁻¹ * (p * ⟪q,w⟫_ℝ) :=
      congrArg (fun t : ℝ => L⁻¹ * t) (real_inner_smul_left q w p)
    _ = L * ⟪q,w⟫_ℝ := by
      dsimp only [p]
      rw [pow_two, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
    _ = L * ⟪d,U w⟫_ℝ := by
      rw [← show U q = d from U.apply_symm_apply d]
      exact congrArg (fun t : ℝ => L * t) (U.inner_map_map q w).symm
    _ = _ := by rw [hInner]; ring

end QG.Scalar.Laboratory
