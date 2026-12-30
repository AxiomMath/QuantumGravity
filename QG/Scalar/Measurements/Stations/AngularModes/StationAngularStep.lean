import QG.Scalar.Measurements.Stations.AngularModes.StationAngularTransport
import QG.Scalar.Measurements.NullFaces.Flux.FaceParseval

/-! A coefficient recurrence using the angular symbol and the transport term. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Scalar.Barriers
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private angularLaplace_coefficient angularLaplace_smooth from QG.Scalar.Measurements.NullFaces.Flux.FaceParseval
open private solid_continuous_integrable from QG.Scalar.Measurements.Area.Focusing.AngularGreen

/-- At a fixed harmonic index the symbol equation eliminates the principal
term, leaving the angular Laplacian of the amplitude and its transport term. -/
theorem stationAngularStep {A B f : Function3}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ f)
    {R : ℝ} (hR : 0 < R) (θ : ℝ) (i : QG.Scalar.Laboratory.SolidHarmonicIndex)
    (h : ∀ n : Angle, (stationAngularSymbol f n.val -
      ((i.1 : ℝ) * (i.1 + 1)) / R ^ 2) * B n.val = A n.val) :
    R ^ 2 * QG.Scalar.Laboratory.solidCoefficient (fun x => A x * Real.cos (R * f x + θ)) i =
      -(QG.Scalar.Laboratory.solidCoefficient (fun x => QG.Scalar.Laboratory.angularLaplace B x * Real.cos (R * f x + θ)) i +
        R * QG.Scalar.Laboratory.solidCoefficient (fun x => stationAngularTransport B f x *
          Real.cos (R * f x + (θ + Real.pi / 2))) i) := by
  let eigenvalue := (i.1 : ℝ) * (i.1 + 1)
  let cosPhase (θ : ℝ) (x : Space3) := Real.cos (R * f x + θ)
  let aCos (x : Space3) := A x * cosPhase θ x
  let bCos (x : Space3) := B x * cosPhase θ x
  let laplaceCos (x : Space3) := QG.Scalar.Laboratory.angularLaplace B x * cosPhase θ x
  let transportCos (x : Space3) := stationAngularTransport B f x * cosPhase (θ + Real.pi / 2) x
  let pair (F : Function3) (n : Angle) := F n.val * modes.Y i.1 i.2 n.val
  have hCos : ContDiff ℝ ∞ (cosPhase θ) := ((contDiff_const.mul hf).add contDiff_const).cos
  have hBCos : ContDiff ℝ ∞ bCos := hB.mul hCos
  have hPaired (F : Function3) (hF : Continuous F) : Integrable (pair F) solid :=
    solid_continuous_integrable (hF.mul (modes.smooth i.1 i.2 0).continuous)
  have hAi := hPaired aCos (hA.continuous.mul hCos.continuous)
  have hBi := hPaired bCos hBCos.continuous
  have hLi := hPaired (QG.Scalar.Laboratory.angularLaplace bCos) (angularLaplace_smooth hBCos).continuous
  have hLCi := hPaired laplaceCos ((angularLaplace_smooth hB).continuous.mul hCos.continuous)
  have hPoint (n : Angle) : pair (QG.Scalar.Laboratory.angularLaplace bCos) n - eigenvalue * pair bCos n =
      R ^ 2 * pair aCos n + pair laplaceCos n + R * pair transportCos n := by
    have hSymbol : (stationAngularSymbol f n.val - eigenvalue / R ^ 2) * B n.val = A n.val :=
      h n
    have hPrincipal : R ^ 2 * stationAngularSymbol f n.val * B n.val =
        R ^ 2 * A n.val + eigenvalue * B n.val := calc
      _ = R ^ 2 * ((stationAngularSymbol f n.val - eigenvalue / R ^ 2) * B n.val) +
          (eigenvalue / R ^ 2 * R ^ 2) * B n.val := by ring
      _ = _ := by rw [hSymbol, div_mul_cancel₀ _ (pow_ne_zero 2 hR.ne')]
    have hLocal : QG.Scalar.Laboratory.angularLaplace bCos n.val =
        (QG.Scalar.Laboratory.angularLaplace B n.val + R ^ 2 * stationAngularSymbol f n.val * B n.val) *
          cosPhase θ n.val + R * transportCos n.val := by
      simpa only [bCos, cosPhase, transportCos, add_assoc, mul_assoc] using
        (stationAngularTransport_formula (x := n.val) hB.contDiffAt hf.contDiffAt R θ)
    simp only [pair, hLocal, hPrincipal, aCos, bCos, laplaceCos]
    ring
  have hTi : Integrable (fun n => R * pair transportCos n) solid := by
    refine ((hLi.sub (hBi.const_mul eigenvalue)).sub ((hAi.const_mul (R ^ 2)).add hLCi)).congr
      (ae_of_all _ fun n => ?_)
    change pair (QG.Scalar.Laboratory.angularLaplace bCos) n - eigenvalue * pair bCos n -
      (R ^ 2 * pair aCos n + pair laplaceCos n) = R * pair transportCos n
    linarith only [hPoint n]
  have hIntegral := integral_congr_ae (ae_of_all solid hPoint)
  have hSplit := integral_add ((hAi.const_mul (R ^ 2)).add hLCi) hTi
  simp only [Pi.add_apply] at hSplit
  rw [integral_sub hLi (hBi.const_mul eigenvalue), hSplit,
    integral_add (hAi.const_mul (R ^ 2)) hLCi] at hIntegral
  simp only [integral_const_mul] at hIntegral
  change QG.Scalar.Laboratory.solidCoefficient (QG.Scalar.Laboratory.angularLaplace bCos) i - eigenvalue * QG.Scalar.Laboratory.solidCoefficient bCos i =
    R ^ 2 * QG.Scalar.Laboratory.solidCoefficient aCos i + QG.Scalar.Laboratory.solidCoefficient laplaceCos i +
      R * QG.Scalar.Laboratory.solidCoefficient transportCos i at hIntegral
  have hEigen : QG.Scalar.Laboratory.solidCoefficient (QG.Scalar.Laboratory.angularLaplace bCos) i =
      eigenvalue * QG.Scalar.Laboratory.solidCoefficient bCos i :=
    angularLaplace_coefficient (hBCos.of_le (by simp)) i
  rw [hEigen, sub_self] at hIntegral
  change R ^ 2 * QG.Scalar.Laboratory.solidCoefficient aCos i =
    -(QG.Scalar.Laboratory.solidCoefficient laplaceCos i + R * QG.Scalar.Laboratory.solidCoefficient transportCos i)
  linarith only [hIntegral]

end QG.Scalar.Measurements.Stations
