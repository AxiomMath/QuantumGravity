import QG.Scalar.Fields.Flight.Screen.FlightFrameDensity

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

theorem flight_frame_integrated {c : Constants} (B : StationaryEnergy c) (M : FieldInput → ℝ)
    (hM : ∀ᶠ p in 𝓝 (0:FieldInput), AnalyticAt ℝ M p ∧
      ∀ (y : Amp) (a : Auxiliary 2), SmoothEnergy y → p = (coordinates 2 y,a) →
        M p = ∫ x, densityRatePair c (baseDensityValues c y (realizeAux a) x)
          (baseDensityRates c y (realizeAux a) x) (baseDensityRates c y (realizeAux a) x)) :
    ∀ᶠ p in 𝓝 (0:FieldInput), ∀ (y : Amp) (d : Auxiliary 2), SmoothEnergy y →
      p = (coordinates 2 y,d) → xNorm 2 y + ‖d‖ < 2 * B.radius →
      ∀ {v w : Amp}, SmoothEnergy v → SmoothEnergy w → ∀ a b : Auxiliary 2,
        fderiv ℝ (fderiv ℝ B.A) p (coordinates 2 v,a) (coordinates 2 w,b) =
          fderiv ℝ (fderiv ℝ M) p (coordinates 2 v,a) (coordinates 2 w,b) := by
  filter_upwards [hM.eventually_nhds] with p hp
  intro y d hy heq hsize v w hv hw a b
  subst p
  let J := fun (z : Amp) (u : Auxiliary 2) => ∫ x, densityRatePair c
    (baseDensityValues c z (realizeAux u) x)
    (baseDensityRates c z (realizeAux u) x) (baseDensityRates c z (realizeAux u) x)
  have hDensity : HasDerivAt (fun t : ℝ => deriv (fun s : ℝ =>
      J (y + t • v + s • w) (d + t • a + s • b)) 0)
      (fderiv ℝ (fderiv ℝ B.A) (coordinates 2 y,d) (coordinates 2 v,a) (coordinates 2 w,b)) 0 :=
    flight_frame_density B hy hv hw hsize a b
  have hPath := candidateRay_coordinate_deriv (hy 2) (hv 2) d a
  have hT : Tendsto (fun t : ℝ => ((coordinates 2 (y + t • v),d + t • a) : FieldInput))
      (𝓝 0) (𝓝 (coordinates 2 y,d)) := by
    simpa only [zero_smul, add_zero] using hPath.continuousAt.tendsto
  have hBase : AnalyticAt ℝ M (coordinates 2 y,d) := (hp.self_of_nhds).1
  have hOuter := hBase.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hPath (by simp)
  let eval := ContinuousLinearMap.apply ℝ ℝ ((coordinates 2 w,b) : FieldInput)
  apply hDensity.unique
  apply (eval.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hOuter).congr_of_eventuallyEq
  filter_upwards [hT.eventually hp.eventually_nhds] with t ht
  have hSmooth : SmoothEnergy (y + t • v) := fun n => x_add (hy n) (x_smul t (hv n))
  have hRay := candidateRay_coordinate_deriv (hSmooth 2) (hw 2) (d + t • a) b
  have hS : Tendsto
      (fun s : ℝ => ((coordinates 2 (y + t • v + s • w),d + t • a + s • b) : FieldInput))
      (𝓝 0) (𝓝 (coordinates 2 (y + t • v),d + t • a)) := by
    simpa only [zero_smul, add_zero] using hRay.continuousAt.tendsto
  have hAt : AnalyticAt ℝ M (coordinates 2 (y + t • v),d + t • a) :=
    (ht.self_of_nhds).1
  have hInner := hAt.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hRay (by simp)
  have hIntegral : (fun s : ℝ => J (y + t • v + s • w) (d + t • a + s • b)) =ᶠ[𝓝 0]
      (fun s : ℝ => M (coordinates 2 (y + t • v + s • w),d + t • a + s • b)) := by
    filter_upwards [hS.eventually ht] with s hs
    exact (hs.2 _ _ (fun n => x_add (hSmooth n) (x_smul s (hw n))) rfl).symm
  exact (hInner.congr_of_eventuallyEq hIntegral).deriv

end QG.Scalar.Fields
