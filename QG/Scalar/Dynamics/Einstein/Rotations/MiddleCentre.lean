import QG.Scalar.Dynamics.Einstein.Rotations.MiddleArc
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleLabelDeriv
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleScalarContinuous
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleSpeedContinuous
import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourArc
import QG.Scalar.Dynamics.Radiation.Profiles.ClosingListBroadPhase

/-! The canonical representative of a middle arc carries the moving label and phase. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Radiation
open QG.Scalar.Laboratory (newton_energy_label)
open private amplitude_of_ae_eq toAmp_toEnergy_ae from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient
open private weightAmp_real_smul ampLp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ}

/-- The unprofiled moving label and its phase on a signed middle interval. -/
structure MiddleCentre (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (I : Finset ℕ) {l : ℝ} (hl : 1 ≤ l) (y : ℝ → Amp)
    (hf : ∀ s, Amplitude (toAmp c (y s))) (t : ℝ) : Prop where
  smooth : ∀ s, SmoothEnergy (y s)
  continuous : ContinuousOn (fun s => ampLp (toAmp c (y s))) (uIcc 0 t)
  derivative : ∀ s ∈ uIcc 0 t, HasDerivAt (fun q => ampLp (broadLabel c l y q))
    (ampLp (middleSpeed C w I hl (hf s))) s
  weighted : ∀ s ∈ uIcc 0 t, ∀ q, Amplitude (weightAmp (labelWeight 1)
    (broadLabel c l y q - broadLabel c l y s))
  weightedDerivative : ∀ s ∈ uIcc 0 t,
    HasDerivAt (fun q => ampLp (weightAmp (labelWeight 1)
      (broadLabel c l y q - broadLabel c l y s)))
      (ampLp (weightAmp (labelWeight 1) (middleSpeed C w I hl (hf s)))) s
  phase : ∃ θ, BroadColourPhase c l t y (fun s => middleSpeed C w I hl (hf s))
    (fun s => ∑ i ∈ I, -(l^2 * (newtonCubicScalar C w i l (toAmp c (y s)) / l^2) / c.hbar)) θ

/-- The signed arc equations survive the passage to the canonical energy
representative, where they determine the phase on the same interval. -/
theorem MiddleArc.centre {C : WickVertexCubeFamily N} {w : SplittingWindows N c}
    {I : ℕ → Finset ℕ} {L b : ℕ → ℝ} {x : ℕ → Amp} {f : ℕ → ℝ → Amp}
    (h : MiddleArc C w I L b x f) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∀ᶠ n in atTop, ∃ (hl : 1 ≤ L n) (hf : ∀ s, Amplitude (toAmp c (toEnergy c (f n s)))),
      MiddleCentre C w (I n) hl (fun s => toEnergy c (f n s)) hf t := by
  have hTime : uIcc (0 : ℝ) t ⊆ Icc (-1 : ℝ) 1 :=
    uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ht
  filter_upwards [h.motion] with n hn
  obtain ⟨hl, hMotion⟩ := hn
  let y (s : ℝ) := toEnergy c (f n s)
  let F (s : ℝ) := toAmp c (y s)
  let X (s : ℝ) := broadLabel c (L n) y s
  have hEq (s : ℝ) : F s =ᵐ[volume] f n s := toAmp_toEnergy_ae c (f n s)
  have hF (s : ℝ) : Amplitude (F s) := amplitude_of_ae_eq (h.valid n s) (hEq s).symm
  let g (s : ℝ) := middleSpeed C w (I n) hl (hF s)
  have hVelocity (s : ℝ) := middle_support C w (I n) hl (hF s)
  have hWeightEq {u v : Amp} (he : u =ᵐ[volume] v) :
      weightAmp (labelWeight 1) u =ᵐ[volume] weightAmp (labelWeight 1) v := by
    filter_upwards [he] with k hk using congrArg (fun a => (labelWeight 1 k : ℂ) • a) hk
  have hX (s : ℝ) : Amplitude (X s) := line_valid (hF s) (L n)
  have hScaled (s : ℝ) : X s =ᵐ[volume] L n • f n s := (hEq s).const_smul (L n : ℂ)
  have hOldWeight (s : ℝ) : Amplitude (weightAmp (labelWeight 1) (L n • f n s)) := by
    rw [weightAmp_real_smul]
    exact line_valid (h.weighted n s 1) (L n)
  have hXW (s : ℝ) : Amplitude (weightAmp (labelWeight 1) (X s)) :=
    amplitude_of_ae_eq (hOldWeight s) (hWeightEq (hScaled s)).symm
  have hWeightedPath : (fun q => ampLp (weightAmp (labelWeight 1) (X q))) =
      fun q => ampLp (weightAmp (labelWeight 1) (L n • f n q)) :=
    funext fun q => ampLp_congr (hXW q) (hOldWeight q) (hWeightEq (hScaled q))
  have hDerivative (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun q => ampLp (weightAmp (labelWeight 1) (X q)))
        (ampLp (weightAmp (labelWeight 1) (g s))) s := by
    have hG := middle_speed_ae C w (I n) hl (hF s) (h.valid n s) (hEq s)
    have hGWeight := ampLp_congr ((hVelocity s).2.1 1)
      ((middle_support C w (I n) hl (h.valid n s)).2.1 1) (hWeightEq hG)
    rw [hWeightedPath, show ampLp (weightAmp (labelWeight 1) (g s)) = _ from hGWeight]
    exact hMotion s (hTime hs) 1
  have hLabel (s : ℝ) (hs : s ∈ uIcc 0 t) :=
    middle_label_deriv hX hXW (hVelocity s).1 ((hVelocity s).2.1 1) (hDerivative s hs)
  have hXCont : ContinuousOn (fun s => ampLp (X s)) (uIcc 0 t) :=
    fun s hs => (hLabel s hs).1.continuousAt.continuousWithinAt
  have hFCont : ContinuousOn (fun s => ampLp (F s)) (uIcc 0 t) := by
    have hScale : (fun s => ampLp (F s)) = fun s => (L n)⁻¹ • ampLp (X s) := by
      funext s
      change ampLp (F s) = (L n)⁻¹ • ampLp (L n • F s)
      rw [ampLp_real_smul (hF s), inv_smul_smul₀ (zero_lt_one.trans_le hl).ne']
    rw [hScale]
    exact hXCont.const_smul (L n)⁻¹
  refine ⟨hl, hF, ?_⟩
  refine ⟨fun s j => (newton_energy_label c j (h.valid n s) (h.weighted n s (j+1))).1,
    hFCont, fun s hs => (hLabel s hs).1, fun s hs => (hLabel s hs).2.1,
    fun s hs => (hLabel s hs).2.2, ?_⟩
  exact broad_phase (f := X) (g := g) t (middle_scalar_continuous C w (I n) hl hF hFCont)
    (fun s _ => hX s) (fun s _ => (hVelocity s).1) hXCont
    (middle_speed_continuous C w (I n) hl hF hFCont)

end QG.Scalar.Dynamics.Einstein
