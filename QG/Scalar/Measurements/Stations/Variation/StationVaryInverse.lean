import QG.Scalar.Geometry.Flow.StrongTransport
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Differentiation of a physical amplitude through a moving inverse tangent. -/

open Filter MeasureTheory QG.ScalarModel QG.Boson
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open Geometry.DifferenceProof (amplitudeReal mapSub mapValid mapZero real_smul_amp)
open private boundedReal_dist from QG.Scalar.Geometry.Flow.StrongTransport

set_option autoImplicit false

theorem stationVary_inverseDeriv {t K : ℝ} (S : ℝ → Tangent)
    (hK : ∀ᶠ s in 𝓝 t, Geometry.TangentBound K (S s))
    (hc : ∀ a, Amplitude a → ContinuousAt (fun s => ampLp ((S s).inverse a)) t)
    (f : ℝ → Amp) (hf : ∀ s, Amplitude (f s)) {x y : Amp} (hx : Amplitude x) (hy : Amplitude y)
    (h₁ : HasDerivAt (fun s => ampLp (f s)) (ampLp x) t)
    (h₂ : HasDerivAt (fun s => ampLp ((S s).direct ((S t).inverse (f t)))) (ampLp y) t) :
    HasDerivAt (fun s => ampLp ((S s).inverse (f s))) (ampLp ((S t).inverse (x-y))) t := by
  let a := (S t).inverse (f t)
  have ha : Amplitude a := mapValid (S t).continuous.2 (hf t)
  let g (s : ℝ) := (S s).direct a
  have hg (s : ℝ) : Amplitude (g s) := mapValid (S s).continuous.1 ha
  let w (s : ℝ) := f s - g s
  have hw (s : ℝ) : Amplitude (w s) := amplitude_sub (hf s) (hg s)
  have hwt : ampLp (w t) = 0 := by
    change ampLp (f t - g t) = 0
    rw [ampLp_sub (hf t) (hg t), ampLp_congr (hg t) (hf t) ((S t).onto (f t) (hf t)).1, sub_self]
  have hRealLp (r : ℝ) {b : Amp} (hb : Amplitude b) : ampLp (r • b) = r • ampLp b := by
    rw [real_smul_amp, ampLp_smul _ hb]
    rfl
  have hWDeriv : HasDerivAt (fun s => ampLp (w s)) (ampLp (x-y)) t := by
    rw [ampLp_sub hx hy]
    convert h₁.sub h₂ using 1
    exact funext fun s => ampLp_sub (hf s) (hg s)
  let q (s : ℝ) := (s-t)⁻¹ • w s
  have hq (s : ℝ) : Amplitude (q s) := amplitudeReal _ (hw s)
  have hv : Amplitude (x-y) := amplitude_sub hx hy
  have hQ : Tendsto (fun s => ampLp (q s)) (𝓝[≠] t) (𝓝 (ampLp (x-y))) := by
    apply hWDeriv.tendsto_slope.congr
    intro s
    rw [slope_def_module, hwt, sub_zero]
    exact (hRealLp _ (hw s)).symm
  have hFixed : Tendsto (fun s => ampLp ((S s).inverse (x-y))) (𝓝[≠] t)
      (𝓝 (ampLp ((S t).inverse (x-y)))) :=
    (hc _ hv).tendsto.mono_left nhdsWithin_le_nhds
  have hTransport : Tendsto (fun s => ampLp ((S s).inverse (q s))) (𝓝[≠] t)
      (𝓝 (ampLp ((S t).inverse (x-y)))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hBound : Tendsto (fun s => K * dist (ampLp (q s)) (ampLp (x-y)) +
        dist (ampLp ((S s).inverse (x-y))) (ampLp ((S t).inverse (x-y)))) (𝓝[≠] t) (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((tendsto_iff_dist_tendsto_zero.mp hQ).const_mul K).add (tendsto_iff_dist_tendsto_zero.mp hFixed)
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hBound
    filter_upwards [nhdsWithin_le_nhds hK] with s hs
    exact (dist_triangle _ (ampLp ((S s).inverse (x-y))) _).trans
      (add_le_add_left (boundedReal_dist (S s).continuous.2 (fun b hb => (hs.2 b hb).2) (hq s) hv) _)
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply hTransport.congr
  intro s
  let R := (S s).inverse
  have hR : BoundedReal R := (S s).continuous.2
  have hSub : R (w s) =ᵐ[volume] R (f s) - a :=
    (mapSub hR (hf s) (hg s)).trans (EventuallyEq.rfl.sub ((S s).onto a ha).2)
  have hScaled : R (q s) =ᵐ[volume] (s-t)⁻¹ • R (w s) := by
    have hLinear := (hR.choose_spec (w s) (hw s)).2.2 0 zero_amplitude ((s-t)⁻¹)
    rw [add_zero] at hLinear
    filter_upwards [hLinear, mapZero hR] with p hp hZero
    simpa only [Pi.add_apply, hZero, Pi.zero_apply, add_zero] using hp
  have hImage := ampLp_congr (mapValid hR (hq s))
    (amplitudeReal _ (amplitude_sub (mapValid hR (hf s)) ha))
    (hScaled.trans (hSub.const_smul ((s-t)⁻¹)))
  rw [hRealLp _ (amplitude_sub (mapValid hR (hf s)) ha), ampLp_sub (mapValid hR (hf s)) ha] at hImage
  rw [slope_def_module]
  exact hImage

end QG.Scalar.Measurements.Stations
