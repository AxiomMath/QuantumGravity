import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchAngular
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingModePair
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchWeight
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhysicalReflection

/-! The inverse-energy launch plane pairs to zero with scalar and polar modes. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open MeasureTheory Metric ScalarModel ScalarModel.Null Boson QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission Barriers
open scoped ContDiff SchwartzMap ComplexConjugate

set_option autoImplicit false

open QG.Scalar.Evaporation.TerminalPhysicalReflection (mode_realMate)
open private launchWeight_even_combo launchWeight_real_smul
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingLaunchWeight

/-- The exact real launch combination pairs to zero against every non-odd mode. -/
theorem pilotGrazingLaunchModes (c : Constants) (χ : ContDiffBump (0 : Space3)) (a : Space3 → ℂ)
    (ha : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (hAnn : ∀ x ∈ tsupport a, χ.rOut < ‖x‖)
    (b : ℂ) (l : ℝ) (y p : Space3) (m : ℝ)
    (g : Axis × Axis → 𝓢(Space3, ℂ)) (z : Amp)
    (hg : ∀ i j x, g (i,j) x = ((m⁻¹:ℝ):ℂ) * pilotGrazingLaunchTensor χ a b l y p i j x)
    (hz : ∀ k, z k sc = 0 ∧ ∀ i j, z k (tt i j) = faceFlatComplexFourier (g (i,j)) k)
    (hv : Amplitude (toAmp c z)) (a₀ a₁ : ℝ)
    (j : ModeIndex) (hj : j.type ≠ .odd) (v : ℝ → ℂ) (hV : MemLp v 2 volume) :
    pairAmp (BH.mode modes j v) (toAmp c (a₀ • z + a₁ • realMate z)) = 0 := by
  have hSphere (r : ℝ) (hr : 0 < r) :
      (∫ n : Angle, ∑ d : Component, (BH.angularFiber modes j n.val d : ℂ) *
        toAmp c z (r • n.val) d ∂solid) = 0 := by
    let u : ℂ := ((Real.sqrt (c.hbar * r))⁻¹ : ℝ)
    have hPoint (n : Angle) :
        (∑ d : Component, (BH.angularFiber modes j n.val d : ℂ) *
          toAmp c z (r • n.val) d) =
        u * ∑ d : Component, (BH.angularFiber modes j n.val d : ℂ) * z (r • n.val) d := by
      have hNorm : ‖r • n.val‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp n.property, mul_one]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [toAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, hNorm, u]
      ring
    simp only [hPoint, integral_const_mul,
      pilotGrazingLaunchAngular χ a ha hc hAnn b l y p m g z hg hz j hj hr, mul_zero]
  have hVanishing {v' : ℝ → ℂ} (hV' : MemLp v' 2 volume) :
      pairAmp (BH.mode modes j v') (toAmp c z) = 0 :=
    pilotGrazingModePair_zero j hV' hv.1 hSphere
  have hReflected : pairAmp (BH.mode modes j v) (realMate (toAmp c z)) = 0 := by
    have hConjV : MemLp (fun r => conj (v r)) 2 volume := hV.star
    rw [← mate_involutive (BH.mode modes j v), mate_pair, mode_realMate, pair_smul_left,
      hVanishing hConjV, mul_zero, map_zero]
  have hToAmp : toAmp c (a₀ • z + a₁ • realMate z) =
      a₀ • toAmp c z + a₁ • realMate (toAmp c z) :=
    launchWeight_even_combo _ (fun k => by rw [norm_neg]) z a₀ a₁
  rw [hToAmp, launchWeight_real_smul a₀ (toAmp c z),
    launchWeight_real_smul a₁ (realMate (toAmp c z)),
    pair_add_right (amplitude_smul (a₀:ℂ) hv) (amplitude_smul (a₁:ℂ) (mate_valid hv))
      (aperture_mode_valid modes j hV),
    pair_smul_right, pair_smul_right, hVanishing hV, hReflected]
  simp only [mul_zero, add_zero]

end QG.Scalar.Measurements.Stations
