import QG.Scalar.Fields.Newton.Readings.HighArcTerms
import QG.Scalar.Fields.Newton.Readings.HighLineContinuous
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadPhase
import QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel

/-! The scalar phase of the signed laboratory arc. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Radiation
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open private ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement
open private weightAmp_budget labelWeight_nonneg labelWeight_ge_one frequency_labelWeight_le
  from QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
open private softLabel_size from QG.Scalar.Dynamics.Radiation.SoftModes.LargeSoftLabel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "Joint[" c "]" => completedSectors.jointEnergy (Constants.hbar c) 1

/-- The continuous centre and its regular first variation determine the
phase of the laboratory arc, with the free and interaction terms included. -/
theorem high_arc_phase (c : Constants) (l t : ℝ) {y D : ℝ → Amp} {a : Amp → ℝ}
    {B : ℝ → Module.End ℂ (movingEnergyCore Joint[c])}
    (hs : ∀ s, SmoothEnergy (y s) ∧ Amplitude (toAmp c (y s)))
    (hf : Continuous (fun s => ampLp (toAmp c (y s))))
    (hw : ∀ p, Continuous (fun s => ampLp (weightAmp (labelWeight p) (toAmp c (y s)))))
    (ha : ContinuousOn (fun s => a (toAmp c (y s))) (uIcc 0 t))
    (hB : BroadRegular Joint[c] (uIcc 0 t) 1 B)
    (hD : ∀ s ∈ uIcc 0 t, ∃ K : ℝ, NewtonJetLine completedSectors (toAmp c (y s)) a (D s) (B s) K)
    (hwv : ∀ s p, Amplitude (weightAmp (labelWeight p) (toAmp c (y s)))) :
    ∃ θ, BroadColourPhase c l t y (fun s => highVelocity c l (y s) (D s))
      (fun s => highAction c l (y s) (a (toAmp c (y s)))) θ := by
  let I := uIcc (0 : ℝ) t
  let f (s : ℝ) := toAmp c (y s)
  let ω (k : Space3) := c.hbar * ‖k‖
  have hLine (s : ℝ) (hsI : s ∈ I) : Amplitude (D s) ∧
      ∀ X : Spectrum completedHilbert, Stone X (fun r => completedSectors.displacement (r • D s)) →
        ∀ v : movingEnergyCore Joint[c], Graph X.operator v.val (B s v).val := by
    obtain ⟨_, h⟩ := hD s hsI
    exact ⟨h.valid, h.stone⟩
  have hDCont := high_line_continuous hB hLine
  have hValid (s : ℝ) : Amplitude (f s) := (hs s).2
  have hBudget {g : Amp} (hg : Amplitude g) (hgW : Amplitude (weightAmp (labelWeight 1) g)) :
      Amplitude (weightAmp ω g) ∧ normAmp (weightAmp ω g) ≤ c.hbar * normAmp (weightAmp (labelWeight 1) g) := by
    apply weightAmp_budget hg (measurable_const.mul measurable_norm) hgW c.quantum.le
    intro k
    change |ω k| ≤ c.hbar * |labelWeight 1 k|
    have hω : 0 ≤ ω k := mul_nonneg c.quantum.le (norm_nonneg _)
    rw [abs_of_nonneg hω, abs_of_nonneg (labelWeight_nonneg 1 k)]
    exact (le_mul_of_one_le_right hω (labelWeight_ge_one 0 k)).trans
      (frequency_labelWeight_le c.quantum.le (by decide : 0+1 ≤ 1) k)
  have hWeighted (s : ℝ) : Amplitude (weightAmp ω (f s)) := (hBudget (hValid s) (hwv s 1)).1
  have hWeightedCont : ContinuousOn (fun s => ampLp (weightAmp ω (f s))) I := by
    intro u hu
    apply (ampLp_tendsto hWeighted (hWeighted u)).2
    have hInput := (ampLp_tendsto (fun s => hwv s 1) (hwv u 1)).1 ((hw 1).continuousOn u hu)
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun s => ?_)
      (by simpa only [mul_zero] using hInput.const_mul c.hbar)
    have hSub : Amplitude (weightAmp (labelWeight 1) (f s - f u)) := by
      rw [weightAmp_sub]
      exact amplitude_sub (hwv s 1) (hwv u 1)
    simpa only [weightAmp_sub] using (hBudget (amplitude_sub (hValid s) (hValid u)) hSub).2
  have hEnergy : ContinuousOn (fun s => xNorm 0 (y s)^2) I := by
    have hInner : ContinuousOn (fun s => (⟪ampLp (f s), ampLp (weightAmp ω (f s))⟫_ℂ).re) I :=
      Complex.continuous_re.comp_continuousOn (hf.continuousOn.inner hWeightedCont)
    refine hInner.congr fun s _ => ?_
    have hPair := congrArg Complex.re (ampLp_inner (hValid s) (hWeighted s))
    have hSize := softLabel_size c (hs s).1 (L := 1) zero_le_one
    dsimp only at hSize
    rw [one_smul, one_pow, one_mul] at hSize
    change xNorm 0 (y s)^2 = (⟪ampLp (f s), ampLp (weightAmp ω (f s))⟫_ℂ).re
    rw [hPair, xNorm_zero_eq_normAmp]
    exact (add_left_cancel hSize).symm
  have hAction : ContinuousOn (fun s => highAction c l (y s) (a (f s))) I :=
    continuousOn_const.mul (continuousOn_const.mul (hEnergy.add ha))
  have hLabelCont : ContinuousOn (fun s => ampLp (broadLabel c l y s)) I :=
    ((continuousOn_const (c := l)).smul hf.continuousOn).congr fun s _ => ampLp_real_smul (hValid s) l
  have hSum (s : ℝ) (hsI : s ∈ I) : Amplitude (Complex.I • weightAmp ω (f s) + D s) :=
    amplitude_add (amplitude_smul _ (hWeighted s)) (hLine s hsI).1
  have hVelocityCont : ContinuousOn (fun s => ampLp (highVelocity c l (y s) (D s))) I := by
    have hRotation : ContinuousOn (fun s => Complex.I • ampLp (weightAmp ω (f s))) I :=
      (continuousOn_const (c := Complex.I)).smul hWeightedCont
    refine ((continuousOn_const (c := ((-1/c.hbar)*l))).smul (hRotation.add hDCont)).congr ?_
    intro s hsI
    change ampLp (((-1/c.hbar)*l) • (Complex.I • weightAmp ω (f s) + D s)) = _
    rw [ampLp_real_smul (hSum s hsI), ampLp_add (amplitude_smul _ (hWeighted s)) (hLine s hsI).1,
      ampLp_smul _ (hWeighted s)]
    rfl
  exact broad_phase t hAction (fun s _ => line_valid (hValid s) l)
    (fun s hsI => line_valid (hSum s hsI) _) hLabelCont hVelocityCont

end QG.Scalar.Fields
