import QG.Scalar.BlackHoles.Barriers.Apertures.AperturePortNormDomain
import QG.Scalar.BlackHoles.Barriers.RadialWaves.Harmonics
import QG.Scalar.Measurements.Area.Modular.AreaFlux
import QG.Canonical.StationPlacement

/-! From vanishing spherical coefficients to vanishing amplitude pairings. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter MeasureTheory Metric Set ScalarModel ScalarModel.Null Barriers
open scoped ComplexConjugate

set_option autoImplicit false

open private polar_complex from QG.Scalar.Measurements.Area.Modular.AreaFlux

/-- A vanishing angular coefficient kills pairing with any admissible radial factor. -/
theorem pilotGrazingFiberPair_zero (j : ModeIndex) (v : ℝ → ℂ)
    {f g : Amp} (hf : Amplitude f)
    (hMode : f =ᵐ[volume] fun p i => v ‖p‖ * (BH.angularFiber modes j (Canonical.StationPlacement.direction p) i : ℂ))
    (hg : ∀ d, MemLp (fun k => g k d) 2 volume)
    (h : ∀ r > (0:ℝ), (∫ n : Angle, ∑ d : Component, (BH.angularFiber modes j n.val d : ℂ) *
      g (r • n.val) d ∂solid) = 0) :
    pairAmp f g = 0 := by
  let s (p : Space3) : ℂ :=
    ∑ d : Component, conj (v ‖p‖ *
      (BH.angularFiber modes j (Canonical.StationPlacement.direction p) d : ℂ)) * g p d
  have hEq : (fun p => ∑ d : Component, conj (f p d) * g p d) =ᵐ[volume] s := by
    filter_upwards [hMode] with p hp
    dsimp only [s]
    rw [hp]
  have hInt : Integrable s :=
    (integrable_finsetSum _ fun d _ => (hf.1 d).star.integrable_mul (hg d)).congr hEq
  calc
    pairAmp f g = ∫ p, s p := integral_congr_ae hEq
    _ = ∫ r in Ioi (0:ℝ), (r:ℂ)^2 * ∫ n : Angle, s (r • n.val) ∂solid := polar_complex hInt
    _ = ∫ _r in Ioi (0:ℝ), (0:ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro r hr
      have hnorm (n : Angle) : ‖r • n.val‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hr),
          mem_sphere_zero_iff_norm.mp n.property, mul_one]
      have hDir (n : Angle) : Canonical.StationPlacement.direction (r • n.val) = n.val := by
        rw [Canonical.StationPlacement.direction, hnorm, inv_smul_smul₀ (ne_of_gt hr)]
      have hs (n : Angle) : s (r • n.val) =
          conj (v r) * ∑ d : Component, (BH.angularFiber modes j n.val d : ℂ) * g (r • n.val) d := by
        simp only [s, hnorm, hDir, map_mul, Complex.conj_ofReal, Finset.mul_sum, mul_assoc]
      simp only [hs, integral_const_mul, h r hr, mul_zero]
    _ = 0 := by simp

/-- A vanishing angular coefficient kills pairing with the canonical angular mode. -/
theorem pilotGrazingModePair_zero (j : ModeIndex) {v : ℝ → ℂ} (hv : MemLp v 2 volume)
    {f : Amp} (hf : ∀ d, MemLp (fun k => f k d) 2 volume)
    (h : ∀ r > (0:ℝ), (∫ n : Angle, ∑ d : Component, (BH.angularFiber modes j n.val d : ℂ) *
      f (r • n.val) d ∂solid) = 0) :
    pairAmp (BH.mode modes j v) f = 0 := by
  apply pilotGrazingFiberPair_zero j (fun r => v r / (r : ℂ))
    (aperture_mode_valid modes j hv) ?_ hf h
  exact ae_of_all _ fun k => by
    funext d
    simp only [BH.mode, Canonical.StationPlacement.direction, div_eq_mul_inv]
    ring

end QG.Scalar.Measurements.Stations
