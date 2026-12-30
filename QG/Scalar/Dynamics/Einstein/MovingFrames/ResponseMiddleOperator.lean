import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseMiddleBilinear
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseMiddleScreen
import QG.Scalar.Dynamics.Einstein.Rotations.MiddlePolarSum
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedVelocity

/-! The normalized middle velocity as a bounded quadratic map in one
weighted label norm. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open QG.Scalar.Laboratory (newton_lower_label)
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private weighted_amp_add from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open private ampLp_real_smul weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {c : Constants} {N j₀ : ℕ} {W : Windows} {w : SplittingWindows N c}

private theorem middle_polar_congr (C : WickVertexCubeFamily N) (I : Finset ℕ)
    {L : ℝ} (hL : 1 ≤ L) {f f' g g' : Amp}
    (hf : Amplitude f) (hf' : Amplitude f') (hg : Amplitude g) (hg' : Amplitude g')
    (he : f =ᵐ[volume] f') (he' : g =ᵐ[volume] g') :
    middlePolarSpeed C w I hL hf hg =ᵐ[volume] middlePolarSpeed C w I hL hf' hg' := by
  have hL₀ := zero_lt_one.trans_le hL
  have hShell (i : ℕ) : middlePolar C w i hL hf hg =ᵐ[volume] middlePolar C w i hL hf' hg' :=
    dilate_congr_amp (inv_pos.mpr hL₀)
      (idealColourVelocityPolar_congr completedSectors c (newtonCubicBlock C w i)
        (dilate_valid hL₀ (line_valid hf L)) (dilate_valid hL₀ (line_valid hf' L))
        (dilate_valid hL₀ (line_valid hg L)) (dilate_valid hL₀ (line_valid hg' L))
        (dilate_congr_amp hL₀ (he.const_smul L)) (dilate_congr_amp hL₀ (he'.const_smul L)))
  filter_upwards [(Finset.eventually_all I).mpr fun i _ => hShell i] with k hk
  simp only [middlePolarSpeed, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i hi => hk i hi

/-- At any fixed weight of order at least two, the normalized velocity
is the diagonal of a bounded real bilinear map on the ambient space. -/
theorem response_middle_operator (C : WickVertexCubeFamily N) (hw : Scheduled W j₀ w)
    {m : ℕ} (hm : 2 ≤ m) :
    ∀ᶠ L : ℝ in atTop, ∀ (I : Finset ℕ) (hL : 1 ≤ L),
      ∃ B : RealFrameAmbient →L[ℝ] RealFrameAmbient →L[ℝ] RealFrameAmbient,
        ‖B‖ ≤ Real.sqrt (1 + (W.stage (L^5) : ℝ)) ∧
          ∀ {f : Amp} (hf : Amplitude f), Amplitude (weightAmp (labelWeight m) f) →
            B (ampLp (weightAmp (labelWeight m) f)) (ampLp (weightAmp (labelWeight m) f)) =
              L⁻¹ • ampLp (weightAmp (labelWeight m) (middleSpeed C w I hL hf)) := by
  obtain ⟨D, hD, hW, hAdd, hSmul, hDecode⟩ := response_middle_screen m
  filter_upwards [middle_polar_sum C hw m (ε := 1) one_pos] with L hSum
  intro I hL
  have hL₀ := zero_lt_one.trans_le hL
  let S := Real.sqrt (1 + (W.stage (L^5) : ℝ))
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  let Wt := weightAmp (labelWeight m)
  let read (f : Amp) := ampLp (Wt f)
  have hRead {f g : Amp} (hf : Amplitude (Wt f)) (hg : Amplitude (Wt g)) (he : f =ᵐ[volume] g) :
      read f = read g :=
    ampLp_congr hf hg (he.mono fun k hk => by simp only [Wt, weightAmp, hk])
  have hP {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
      Amplitude (Wt (middlePolarSpeed C w I hL hf hg)) := (middle_polar_support C w I hL hf hg).2.1 m
  let F (x y : RealFrameAmbient) := L⁻¹ • read (middlePolarSpeed C w I hL (hD x) (hD y))
  have hComm (x y : RealFrameAmbient) : F x y = F y x :=
    congrArg (fun z : RealFrameAmbient => L⁻¹ • z)
      (hRead (hP (hD x) (hD y)) (hP (hD y) (hD x)) (middle_polar_comm C w I hL (hD x) (hD y)))
  have hLeftAdd (x v y : RealFrameAmbient) : F (x + v) y = F x y + F v y := by
    have hPol := (middle_polar_congr C I hL (hD (x + v)) (amplitude_add (hD x) (hD v)) (hD y) (hD y)
      (hAdd x v) EventuallyEq.rfl).trans (middle_polar_add_left C w I hL (hD x) (hD v) (hD y))
    have hx := hP (hD x) (hD y)
    have hv := hP (hD v) (hD y)
    have hValid : Amplitude (Wt (middlePolarSpeed C w I hL (hD x) (hD y) +
        middlePolarSpeed C w I hL (hD v) (hD y))) := by
      dsimp only [Wt]
      rw [weighted_amp_add]
      exact amplitude_add hx hv
    dsimp only [F, read]
    rw [← smul_add, ← ampLp_add hx hv, ← weighted_amp_add]
    exact congrArg (fun z : RealFrameAmbient => L⁻¹ • z) (hRead (hP (hD (x + v)) (hD y)) hValid hPol)
  have hLeftSmul (t : ℝ) (x y : RealFrameAmbient) : F (t • x) y = t • F x y := by
    have hPol := (middle_polar_congr C I hL (hD (t • x)) (line_valid (hD x) t) (hD y) (hD y)
      (hSmul t x) EventuallyEq.rfl).trans (middle_polar_smul_left C w I hL (hD x) (hD y) t)
    have hx := hP (hD x) (hD y)
    have hValid : Amplitude (Wt (t • middlePolarSpeed C w I hL (hD x) (hD y))) := by
      dsimp only [Wt]
      rw [weightAmp_real_smul]
      exact line_valid hx t
    dsimp only [F, read]
    rw [smul_comm t L⁻¹, ← ampLp_real_smul hx t, ← weightAmp_real_smul]
    exact congrArg (fun z : RealFrameAmbient => L⁻¹ • z) (hRead (hP (hD (t • x)) (hD y)) hValid hPol)
  have hBound (x y : RealFrameAmbient) : ‖F x y‖ ≤ S * ‖x‖ * ‖y‖ := by
    have hY := newton_lower_label hm (hD y) (hW y).1
    have hRaw := hSum I hL (hD x) (hD y) (hW x).1 hY.1
    have hYNorm := hY.2.trans (hW y).2
    dsimp only [F, read]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL₀.le), ampLp_norm (hP (hD x) (hD y))]
    calc
      _ ≤ L⁻¹ * ((L * 1 * S) * normAmp (Wt (D x)) * normAmp (weightAmp (labelWeight 2) (D y))) :=
        mul_le_mul_of_nonneg_left hRaw (inv_nonneg.mpr hL₀.le)
      _ ≤ L⁻¹ * ((L * 1 * S) * ‖x‖ * ‖y‖) := by
        have hLS : 0 ≤ L * 1 * S := mul_nonneg (mul_nonneg hL₀.le zero_le_one) hS
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left (hW x).2 hLS) hYNorm
            (Real.sqrt_nonneg _) (mul_nonneg hLS (norm_nonneg _)))
          (inv_nonneg.mpr hL₀.le)
      _ = _ := by
        rw [mul_one, ← mul_assoc L⁻¹, ← mul_assoc L⁻¹, ← mul_assoc L⁻¹,
          inv_mul_cancel₀ hL₀.ne', one_mul]
  let A := LinearMap.mk₂ ℝ F hLeftAdd hLeftSmul
    (fun x y z => by rw [hComm x (y + z), hLeftAdd, hComm y x, hComm z x])
    (fun t x y => by rw [hComm x (t • y), hLeftSmul, hComm y x])
  have hA (x y : RealFrameAmbient) : ‖A x y‖ ≤ S * ‖x‖ * ‖y‖ := hBound x y
  refine ⟨A.mkContinuous₂ S hA, A.mkContinuous₂_norm_le hS hA, ?_⟩
  intro f hf hfW
  let x := ampLp (Wt f)
  have he : D x =ᵐ[volume] f := hDecode hfW
  have hPol := (middle_polar_congr C I hL (hD x) hf (hD x) hf he he).trans
    (middle_polar_diagonal C w I hL hf)
  change L⁻¹ • read (middlePolarSpeed C w I hL (hD x) (hD x)) =
    L⁻¹ • read (middleSpeed C w I hL hf)
  exact congrArg (fun z : RealFrameAmbient => L⁻¹ • z)
    (hRead (hP (hD x) (hD x)) ((middle_support C w I hL hf).2.1 m) hPol)

end QG.Scalar.Dynamics.Einstein
