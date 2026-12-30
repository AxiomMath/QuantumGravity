import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleGeodesicVariation
import QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleFourierJets

/-! The tangential derivative of the actual Cartesian acceleration. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open private freeMetricEntry from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleMetricRegular
open private rayDisplacement from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleDisplacement

private theorem derivative_freeMetricEntry_on_angularCurve
    {c : Constants} {z : Amp} (hz : Annular z)
    (i j : Axis) {P K : ℝ → Four} {p' k' : Four}
    (hP : HasDerivAt P p' 0) (hK : HasDerivAt K k' 0) :
    let h := fun x => freeMetricEntry c z x i j
    HasDerivAt (fun s => fderiv ℝ h (P s) (K s))
      ((fderiv ℝ (fun x => fderiv ℝ h x (K 0)) (P 0)) p' +
        (fderiv ℝ h (P 0)) k') 0 := by
  intro h
  have hL : Differentiable ℝ (fderiv ℝ h) :=
    ((freeMetricEntry_contDiff c hz i j 2).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have hComp := ((hL (P 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hP).clm_apply hK
  have he := (ContinuousLinearMap.apply ℝ ℝ (K 0)).hasFDerivAt.comp (P 0) (hL (P 0)).hasFDerivAt
  change HasFDerivAt (fun x => fderiv ℝ h x (K 0)) _ (P 0) at he
  rw [he.fderiv]
  simpa [add_comm] using hComp

/-- Cartesian angular acceleration from the free first and second metric jets. -/
def freeAngularAcceleration (c : Constants) (z : Amp) (p K : Four)
    (n X : Space3) (r : ℝ) (l : Axis) : ℝ :=
  let Y : Four := (0,X)
  let W : Four := (0,r • X)
  let h := fun i j x => freeMetricEntry c z x i j
  show ℝ from -(∑ j : Axis, (X j * fderiv ℝ (h l j) p K +
      n j * (fderiv ℝ (fun x => fderiv ℝ (h l j) x K) p W + fderiv ℝ (h l j) p Y))) +
    (∑ i : Axis, ∑ j : Axis, ((X i * n j + n i * X j) * d4 (h i j) l.succ p +
      n i * n j * fderiv ℝ (d4 (h i j) l.succ) p W)) / 2

/-- Angular differentiation of the physical spatial acceleration retains
the derivatives of the generator as well as the derivatives of the metric. -/
theorem matchedSky_spatialAcceleration_hasDerivAt_angle
    {c : Constants} {I : Band} {z : Amp} (hz : Annular z) {U : ℝ → Rays}
    (hU : Canonical.FlatCone.RaysAt c I z U) {r : ℝ} (hr : 0 < r)
    {γ : ℝ → Space3} {X : Space3} (hγ : HasDerivAt γ X 0)
    (hUnit : ∀ᶠ s in 𝓝 (0 : ℝ), ‖γ s‖ = 1) (l : Axis) :
    let n := γ 0
    let p : Four := (2 * I.center-r,r • n)
    let K : Four := (-1,n)
    HasDerivAt (fun s => (deriv (deriv (fun t => rayDisplacement U (γ s,t))) r).2 l)
      (freeAngularAcceleration c z p K n X r l) 0 := by
  intro n p K
  let Y : Four := (0,X)
  let W : Four := (0,r • X)
  let h := fun i j x => freeMetricEntry c z x i j
  let P (s : ℝ) : Four := (2 * I.center-r,r • γ s)
  let V (s : ℝ) : Four := (-1,γ s)
  let A (s : ℝ) : ℝ := -(∑ j : Axis, γ s j * fderiv ℝ (h l j) (P s) (V s)) +
    (∑ i : Axis, ∑ j : Axis, γ s i * γ s j * d4 (h i j) l.succ (P s)) / 2
  have hP : HasDerivAt P W 0 := (hasDerivAt_const 0 _).prodMk (hγ.const_smul r)
  have hV : HasDerivAt V Y 0 := (hasDerivAt_const 0 _).prodMk hγ
  have hc (j : Axis) : HasDerivAt (fun s => γ s j) (X j) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
  have hOne (j : Axis) := (hc j).mul
    (derivative_freeMetricEntry_on_angularCurve (c := c) hz l j hP hV)
  have hTwo (i j : Axis) : HasDerivAt (fun s => d4 (h i j) l.succ (P s))
      (fderiv ℝ (d4 (h i j) l.succ) p W) 0 := by
    have hD : ContDiff ℝ 1 (d4 (h i j) l.succ) :=
      QG.Scalar.Geometry.Gauge.d4_smooth (freeMetricEntry_contDiff c hz i j 2) _
    exact ((hD.differentiable one_ne_zero (P 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hP)
  have hd₁ := (HasDerivAt.fun_sum (u := (Finset.univ : Finset Axis)) fun j _ => hOne j).neg
  have hd₂ := (HasDerivAt.fun_sum (u := (Finset.univ : Finset Axis)) fun i _ =>
    HasDerivAt.fun_sum (u := (Finset.univ : Finset Axis)) fun j _ =>
      ((hc i).mul (hc j)).mul (hTwo i j)).div_const 2
  have he : (fun s => (deriv (deriv (fun t => rayDisplacement U (γ s,t))) r).2 l) =ᶠ[𝓝 0] A := by
    filter_upwards [hUnit] with s hs
    let angle : Angle := ⟨γ s, mem_sphere_zero_iff_norm.mpr hs⟩
    exact matchedSky_spatialAcceleration_firstVariation hz hU angle hr l
  apply HasDerivAt.congr_of_eventuallyEq (f := A) _ he
  apply (hd₁.add hd₂).congr_deriv
  simp only [freeAngularAcceleration, p, K, n, P, V, h, Y, W, Pi.mul_apply]


end QG.Scalar.Laboratory
