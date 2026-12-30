import QG.Scalar.Fields.Operators.InfraredGenerator
import QG.Scalar.Geometry.Normalization.DifferenceCalculus
import QG.Scalar.Geometry.Normalization.WeakSlope
import QG.Scalar.Geometry.Flow.WordNorm
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.BH.RegularFlow
open Filter QG.ScalarModel QG.Boson QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Geometry.DifferenceProof
open scoped Topology

set_option autoImplicit false
set_option maxHeartbeats 900000

theorem stationVelocityPath_derivative {c : Constants} {t : ℝ} {g : ℝ → Amp} {u : Amp}
    (hg : ∀ᶠ s in 𝓝 t, X 2 (g s)) (hu : X 2 u)
    (hd : HasDerivAt (coordinates 2 ∘ g) (coordinates 2 u) t) :
    HasDerivAt (fun s => ampLp (toAmp c (vectorField (g s))))
      (ampLp (toAmp c (vectorField u))) t := by
  let velocity (a : Amp) := toAmp c (vectorField a)
  let L := QG.Scalar.Fields.infraredGenerator c
  let G (s : ℝ) := L (coordinates 2 (g s))
  let U := L (coordinates 2 u)
  let B := Real.sqrt (Fintype.card Component)
  have hG : HasDerivAt G U t := L.hasFDerivAt.comp_hasDerivAt t hd
  have hPhysical {a : Amp} (ha : X 2 a) :
      Amplitude (velocity a) ∧ coordinates 0 (velocity a) = L (coordinates 2 a) :=
    QG.Scalar.Fields.infraredGenerator_apply ha
  have hZero {a : Amp} (ha : Amplitude a) : X 0 a := by
    have hWeight : xWeight 0 a = a := by
      funext k
      simp [xWeight, weightedAmp]
    simpa only [X, hWeight] using ha
  have hRealLp (r : ℝ) {a : Amp} (ha : Amplitude a) : ampLp (r • a) = r • ampLp a := by
    rw [real_smul_amp, ampLp_smul _ ha]
    rfl
  have ht := hPhysical hg.self_of_nhds
  have hU := hPhysical hu
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hBound : Tendsto (fun s => B * dist (slope G t s) U) (𝓝[≠] t) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_iff_dist_tendsto_zero.mp hG.tendsto_slope).const_mul B
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hBound
  filter_upwards [nhdsWithin_le_nhds hg] with s hs
  have hS := hPhysical hs
  let q := (s-t)⁻¹ • (velocity (g s) - velocity (g t))
  have hq : Amplitude q := amplitudeReal _ (amplitude_sub hS.1 ht.1)
  have hqLp : ampLp q = slope (fun r => ampLp (velocity (g r))) t s := by
    rw [slope_def_module, show q = (s-t)⁻¹ • (velocity (g s) - velocity (g t)) from rfl,
      hRealLp _ (amplitude_sub hS.1 ht.1), ampLp_sub hS.1 ht.1]
  have hqCoordinates : coordinates 0 q = slope G t s := by
    rw [slope_def_module, show q = (s-t)⁻¹ • (velocity (g s) - velocity (g t)) from rfl,
      coordinates_smul _ (x_sub (hZero hS.1) (hZero ht.1)),
      coordinates_sub (hZero hS.1) (hZero ht.1), hS.2, ht.2]
  calc
    _ = normAmp (q - velocity u) := by
      change dist (slope (fun r => ampLp (velocity (g r))) t s) (ampLp (velocity u)) = _
      rw [← hqLp, dist_eq_norm, ← ampLp_sub hq hU.1, ampLp_norm (amplitude_sub hq hU.1)]
    _ ≤ B * ‖coordinates 0 (q - velocity u)‖ := by
      rw [← xNorm_zero_eq_normAmp]
      exact xNorm_le_coordinates (x_sub (hZero hq) (hZero hU.1))
    _ = _ := by
      rw [coordinates_sub (hZero hq) (hZero hU.1), hqCoordinates, hU.2, dist_eq_norm]

end QG.Scalar.Measurements.Stations
