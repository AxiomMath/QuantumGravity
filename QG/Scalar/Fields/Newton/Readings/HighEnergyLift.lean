import QG.Scalar.Fields.Operators.Restart
import QG.Scalar.Fields.Slices.SliceProbeEnergy
import QG.Scalar.Geometry.Flow.ScaleLimit
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLabel
import QG.Scalar.Laboratory.Newton.Shear.NewtonLabelDerivative
import QG.Scalar.Dynamics.Radiation.SoftModes.BroadDifferential
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadTangentLift

/-! Recover a smooth energy trajectory from the tangent at an arbitrary anchor date. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Radiation
open QG.Scalar.Geometry (AmpCore amplitudeSpace amplitudePoint x_add)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order)
open private toAmp_add from QG.Scalar.Fields.Operators.Restart
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

/-- The weighted velocity lifts an amplitude trajectory to the common energy
core through the prescribed representative at any date of the signed segment. -/
theorem high_energy_lift (c : Constants) {t r : ℝ} (hr : r ∈ uIcc 0 t)
    {v : ℝ → amplitudeSpace} {g : ℝ → Amp}
    (hg : BroadSmoothCurve (uIcc 0 t) g)
    (hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun u => (v u).1) (ampLp (g s)) s)
    {y : Amp} (hy : AmpCore c y) (hi : v r = amplitudePoint hy.2) :
    ∃ z : ℝ → Amp, ∃ hz : ∀ s, AmpCore c (z s),
      z r = y ∧ ∀ s ∈ uIcc 0 t, v s = amplitudePoint (hz s).2 ∧
        HasDerivAt (fun u => ampLp (z u)) (ampLp (toEnergy c (g s))) s := by
  let w (s : ℝ) := v s - v 0
  have hZero (m : ℕ) : Amplitude (weightAmp (labelWeight m) (0 : Amp)) := by
    rw [show weightAmp (labelWeight m) (0 : Amp) = 0 by funext k; simp [weightAmp]]
    exact zero_amplitude
  have hInit : w 0 = amplitudePoint zero_amplitude := by
    change v 0 - v 0 = amplitudePoint zero_amplitude
    rw [sub_self]
    exact (Subtype.ext ampLp_zero).symm
  have hDiff (s : ℝ) (hs : s ∈ uIcc 0 t) :
      HasDerivAt (fun u => (w u).1) (ampLp (g s)) s := by
    simpa only [w, Submodule.coe_sub] using (hd s hs).sub_const (v 0).1
  obtain ⟨x, hx, hxW, hLift⟩ := broad_tangent_lift zero_amplitude hZero hInit
    hg.valid hDiff hg.weighted hg.continuousWeighted
  let δ (s : ℝ) := x s - x r
  let z (s : ℝ) := y + toEnergy c (δ s)
  have hδ (s : ℝ) : Amplitude (δ s) := amplitude_sub (hx s) (hx r)
  have hδW (s : ℝ) (m : ℕ) : Amplitude (weightAmp (labelWeight m) (δ s)) := by
    dsimp only [δ]
    rw [weightAmp_sub]
    exact amplitude_sub (hxW s m) (hxW r m)
  have hToAmp (s : ℝ) : toAmp c (z s) =ᵐ[volume] toAmp c y + δ s := by
    dsimp only [z]
    rw [toAmp_add]
    filter_upwards [toAmp_toEnergy c (δ s)] with k hk
    simp only [Pi.add_apply, hk]
  have hz (s : ℝ) : AmpCore c (z s) :=
    ⟨fun m => x_add (hy.1 m) (QG.Scalar.Laboratory.newton_energy_label c m (hδ s) (hδW s (m+1))).1,
      (amplitude_congr (hToAmp s)).mpr (amplitude_add hy.2 (hδ s))⟩
  have hAnchor : z r = y := by
    have hEnergyZero : toEnergy c (0 : Amp) = 0 := by
      funext k
      simp [toEnergy, weightedAmp]
    simp only [z, δ, sub_self, hEnergyZero, add_zero]
  have hyValid : Amplitude y := (amplitude_norm_of_order (hy.1 0)).1
  have hEnergyValid (u : ℝ) : Amplitude (toEnergy c (δ u)) :=
    (QG.Scalar.Laboratory.newton_label_lower_amplitudes c (hδ u) (hδW u 1)).1
  refine ⟨z, hz, hAnchor, fun s hs => ⟨?_, ?_⟩⟩
  · apply Subtype.ext
    change (v s).1 = ampLp (toAmp c (z s))
    have hPos := ampLp_congr (hz s).2 (amplitude_add hy.2 (hδ s)) (hToAmp s)
    have hAnchorPoint : (v r).1 = ampLp (toAmp c y) := congrArg Subtype.val hi
    rw [hPos, ampLp_add hy.2 (hδ s), ← hAnchorPoint]
    dsimp only [δ]
    rw [ampLp_sub (hx s) (hx r), (hLift s hs).1, (hLift r hr).1]
    simp only [w, Submodule.coe_sub]
    abel
  · have hWeighted : HasDerivAt
        (fun u => ampLp (weightAmp (labelWeight 1) ((1:ℝ) • δ u)))
        (ampLp (weightAmp (labelWeight 1) (g s))) s := by
      have h := ((hLift s hs).2.2).sub_const (ampLp (weightAmp (labelWeight 1) (x r)))
      simpa only [one_smul, δ, weightAmp_sub, fun u => ampLp_sub (hxW u 1) (hxW r 1)] using h
    have hEnergy : HasDerivAt (fun u => ampLp (toEnergy c (δ u)))
        (ampLp (toEnergy c (g s))) s := by
      simpa only [one_smul] using
        (QG.Scalar.Laboratory.newton_label_derivative c hδ (fun u => hδW u 1) (hg.valid s hs)
          (hg.weighted s hs 1) hWeighted).2.1
    have hSum (u : ℝ) : ampLp (z u) = ampLp y + ampLp (toEnergy c (δ u)) :=
      ampLp_add hyValid (hEnergyValid u)
    simp_rw [hSum]
    exact hEnergy.const_add (ampLp y)

end QG.Scalar.Fields
