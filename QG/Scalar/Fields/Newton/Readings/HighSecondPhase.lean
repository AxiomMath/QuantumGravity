import QG.Scalar.Fields.Newton.Readings.HighFiniteSlope
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckReading

/-! The second scalar derivative along a physical label line in the strong phase. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow Geometry.Dirichlet Scattering QG.Scalar.Laboratory
open QG.Scalar.Geometry (coordinates_add coordinates_smul x_add x_smul)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- On a weighted label line, the second derivative is the physical pairing
of the linearized gradient with the line's strong direction. -/
theorem high_second_phase (c : Constants) {F : E → ℝ} {a : Amp → ℝ}
    (hF : NewtonKernelPair F) (hs : ContDiff ℝ ∞ (newtonGradient F))
    (hVal : ∀ {f : Amp}, Amplitude f → ∀ hf : X 2 (toEnergy c f), F (trialStrongPoint hf) = a f)
    {y v : Amp} (hy : X 2 y) (hf : Amplitude (toAmp c y)) (hv : Amplitude v)
    (hw : X 2 (toEnergy c v)) :
    let u := newtonPoint (toEnergy c v)
    HasDerivAt (deriv (fun r : ℝ => a (toAmp c y + r • v)))
      (trialWeakPhasePair (fderiv ℝ (newtonGradient F) (newtonPoint y) u) u) 0 := by
  let f := toAmp c y
  let x := newtonPoint y
  let u := newtonPoint (toEnergy c v)
  let p (r : ℝ) := x + r • u
  let b (r : ℝ) := a (f + r • v)
  have hRound := toEnergy_toAmp c y
  have hy' : X 2 (toEnergy c f) := x_of_ae hy hRound.symm
  have hInit : trialStrongPoint hy' = x := by
    change trialStrongPoint hy' = newtonPoint y
    rw [newton_point_eq hy]
    exact Subtype.ext (SmallBranch.coordinates_congr hy' hy hRound)
  have hValue : b = F ∘ p := by
    funext r
    have hE := trialPlanckEnergyLine c f v r
    have ht : X 2 (toEnergy c (f + r • v)) := hE.symm ▸ x_add hy' (x_smul r hw)
    have hPoint : trialStrongPoint ht = p r := by
      change trialStrongPoint ht = x + r • newtonPoint (toEnergy c v)
      rw [← hInit, newton_point_eq hw]
      apply Subtype.ext
      change coordinates 2 (toEnergy c (f + r • v)) =
        coordinates 2 (toEnergy c f) + r • coordinates 2 (toEnergy c v)
      rw [hE, coordinates_add hy' (x_smul r hw), coordinates_smul r hw]
    exact (hVal (amplitude_add hf (line_valid hv r)) ht).symm.trans (congrArg F hPoint)
  have hLine (r : ℝ) : HasDerivAt p u r := by
    simpa only [one_smul] using ((hasDerivAt_id' r).smul_const u).const_add x
  have hFirst : deriv b = fun r => trialWeakPhasePair (newtonGradient F (p r)) u := by
    funext r
    rw [hValue]
    exact ((hF (p r)).comp_hasDerivAt r (hLine r)).deriv
  have hGrad := ((hs.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hLine 0) (by simp [p]))
  change HasDerivAt (deriv b) (trialWeakPhasePair (fderiv ℝ (newtonGradient F) x u) u) 0
  rw [hFirst]
  simpa only [Function.comp_def, ContinuousLinearMap.flip_apply] using
    (trialWeakPhasePair.flip u).hasFDerivAt.comp_hasDerivAt 0 hGrad

end QG.Scalar.Fields
