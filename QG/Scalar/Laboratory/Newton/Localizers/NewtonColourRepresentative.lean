import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourOrdered

/-! The terminal representative of a signed pair of Newton colour motions. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Fields
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

private theorem newton_colour_motion_congr {c : Constants} {s : Schedule} {visible : ℕ}
    {stage : ℕ → ℕ} {K H : ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {b L t p M A : ℝ} {f f' : ℝ → Amp}
    (motion : NewtonColourMotion c s visible stage K H near b L t p M A f)
    (he : ∀ u, f' u =ᵐ[volume] f u) :
    NewtonColourMotion c s visible stage K H near b L t p M A f' := by
  obtain ⟨hf, hw, localTest⟩ := motion
  have hwEq (j : ℕ) (u : ℝ) :
      weightAmp (labelWeight j) (f' u) =ᵐ[volume] weightAmp (labelWeight j) (f u) :=
    (he u).mono fun k hk => by simp only [weightAmp, hk]
  have hEnergy (u : ℝ) : toEnergy c (f' u) =ᵐ[volume] toEnergy c (f u) :=
    (he u).mono fun k hk => by simp only [toEnergy, weightedAmp, hk]
  have hNorm (u : ℝ) : normAmp (toEnergy c (f' u)) = normAmp (toEnergy c (f u)) :=
    normAmp_congr (hEnergy u)
  have hf' (u : ℝ) : Amplitude (f' u) := (amplitude_congr (he u)).mpr (hf u)
  have hScaled (u : ℝ) : L • f' u =ᵐ[volume] L • f u :=
    (he u).mono fun k hk => by simp only [Pi.smul_apply, hk]
  have hPath : (fun u => ampLp (L • f' u)) = fun u => ampLp (L • f u) :=
    funext fun u => ampLp_congr (line_valid (hf' u) L) (line_valid (hf u) L) (hScaled u)
  have hWeightedPath : (fun u => ampLp (weightAmp (labelWeight 1) (L • f' u))) =
      fun u => ampLp (weightAmp (labelWeight 1) (L • f u)) := by
    funext u
    have hScaledWeight : weightAmp (labelWeight 1) (L • f' u) =ᵐ[volume]
        weightAmp (labelWeight 1) (L • f u) :=
      (hScaled u).mono fun k hk => by simp only [weightAmp, hk]
    have hValid : Amplitude (weightAmp (labelWeight 1) (L • f u)) := by
      rw [weightAmp_real_smul]
      exact line_valid (hw u) L
    exact ampLp_congr ((amplitude_congr hScaledWeight).mpr hValid) hValid hScaledWeight
  have hDisplacement (u : ℝ) : completedSectors.displacement (L • f' u) =
      completedSectors.displacement (L • f u) :=
    completedSectors.displacement_congr (line_valid (hf' u) L) (line_valid (hf u) L) (hScaled u)
  have hInput (u : ℝ) (v : completedHilbert.E) :
      newtonColourInput c L (f' u) v = newtonColourInput c L (f u) v := by
    simp only [newtonColourInput, hNorm, hDisplacement]
  refine ⟨hf', fun u => (amplitude_congr (hwEq 1 u)).mpr (hw u), ?_⟩
  intro d u hu
  obtain ⟨huW, huE, hb, huN, hDrift, g, hg, hg₁, hg₁₇, hgN, hd₁, hd₂, test⟩ := localTest u hu
  refine ⟨fun j => (amplitude_congr (hwEq j u)).mpr (huW j),
    (amplitude_congr (hEnergy u)).mpr huE, ?_, ?_, ?_, g, hg, hg₁, hg₁₇, hgN, ?_, ?_, ?_⟩
  · simpa only [hNorm] using hb
  · simpa only [normAmp_congr (hwEq 17 u)] using huN
  · simpa only [d, hNorm] using hDrift
  · rwa [hPath]
  · rwa [hWeightedPath]
  · intro E U P δ v y hCut hy hyN G hG z hz w
    simpa only [E, U, P, δ, w, d, hNorm, hDisplacement, hInput] using
      test v y hCut hy hyN G hG z hz

/-- Replacing the terminal amplitude by an almost-everywhere equal
representative gives a pair with the same two motion estimates. -/
theorem NewtonColourPair.terminal_ae {c : Constants} {s : Schedule} {visible : ℕ}
    {stage : ℕ → ℕ} {K H : Bool → ℕ → ℕ → Op completedHilbert}
    {near : ℕ → Op completedHilbert} {rev : Bool} {b L p A D : ℝ} {x y y' : Amp}
    (pair : NewtonColourPair c s visible stage K H near rev b L p A D x y)
    (he : y' =ᵐ[volume] y) : NewtonColourPair c s visible stage K H near rev b L p A D x y' := by
  classical
  let t : ℝ := if rev then -1 else 1
  obtain ⟨f, g, M, N, hx, join, hy, hM, hN, price, hf, hg⟩ := pair
  let g' := Function.update g t y'
  change g t = y at hy
  have ht : (0 : ℝ) ≠ t := by cases rev <;> norm_num [t]
  have hEnd : g' t = y' := Function.update_self t y' g
  have hSame (u : ℝ) : g' u =ᵐ[volume] g u := by
    by_cases hu : u = t
    · subst u
      rwa [hEnd, hy]
    · exact EventuallyEq.of_eq (Function.update_of_ne hu y' g)
  exact ⟨f, g', M, N, hx, join.trans (Function.update_of_ne ht y' g).symm, hEnd,
    hM, hN, price, hf, newton_colour_motion_congr hg hSame⟩

end QG.Scalar.Laboratory
