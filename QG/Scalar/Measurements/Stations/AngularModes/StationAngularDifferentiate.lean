import QG.Scalar.Measurements.Stations.AngularModes.StationAngularWave
import QG.Geometry.Constraints.Momentum

/-! Differentiation of the angular synthesis with a coefficient supported in the chart. -/

noncomputable section

open Filter QG.ScalarModel
open scoped BigOperators ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem coord_smooth {x : Space3} (hx : x 0 ≠ 0) (i : Axis) :
    ContDiffAt ℝ ∞ (fun y => stationAngularCoord y i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x (stationAngularCoord_smooth hx)

private theorem osc_smooth {x : Space3} (hx : x 0 ≠ 0) (l u θ : ℝ) :
    ContDiffAt ℝ ∞ (stationAngularOsc l u θ) x := by
  have h₁ : ContDiffAt ℝ ∞ (fun y => l * stationAngularCoord y 1) x :=
    contDiffAt_const.mul (coord_smooth hx 1)
  have h₂ : ContDiffAt ℝ ∞ (fun y => u * stationAngularCoord y 2) x :=
    contDiffAt_const.mul (coord_smooth hx 2)
  exact ((h₁.add h₂).add contDiffAt_const).cos

private theorem osc_partial {x : Space3} (hx : x 0 ≠ 0) (l u θ : ℝ) (j : Axis) :
    partialD (stationAngularOsc l u θ) j x =
      stationAngularOsc l u (θ + Real.pi/2) x *
        (l * partialD (fun y => stationAngularCoord y 1) j x +
          u * partialD (fun y => stationAngularCoord y 2) j x) := by
  have h₁ := ((coord_smooth hx 1).differentiableAt (by simp)).hasFDerivAt.const_mul l
  have h₂ := ((coord_smooth hx 2).differentiableAt (by simp)).hasFDerivAt.const_mul u
  have hDerivative := ((h₁.add h₂).add_const θ).cos
  change HasFDerivAt (stationAngularOsc l u θ) _ x at hDerivative
  rw [partialD, hDerivative.fderiv]
  simp only [stationAngularOsc, partialD, smul_apply, add_apply, Pi.add_apply,
    smul_eq_mul, ← add_assoc, Real.cos_add_pi_div_two]

private theorem wave_eq_sum {ι : Type} [Fintype ι] (A : Function3) (p : ℝ)
    (m : ι → ℕ × ℕ) (θ a : ι → ℝ) :
    stationAngularWave A p m θ a = fun x =>
      A x * ∑ i, a i * stationAngularOsc (p * ((m i).1 : ℝ)) (p * ((m i).2 : ℝ)) (θ i) x :=
  rfl

/-- A smooth coefficient with chart-supported topological support gives a globally smooth wave. -/
theorem stationAngularWave_smooth {ι : Type} [Fintype ι] {A : Function3}
    (hA : ContDiff ℝ ∞ A) (hs : ∀ x ∈ tsupport A, x 0 ≠ 0) (p : ℝ)
    (m : ι → ℕ × ℕ) (θ a : ι → ℝ) :
    ContDiff ℝ ∞ (stationAngularWave A p m θ a) := by
  rw [wave_eq_sum, contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport A
  · apply hA.contDiffAt.mul (ContDiffAt.sum fun i _ => ?_)
    exact contDiffAt_const.mul (osc_smooth (hs x hx) _ _ _)
  · have hConst : ContDiffAt ℝ ∞ (fun _ : Space3 => (0 : ℝ)) x := contDiffAt_const
    apply hConst.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [hy, Pi.zero_apply, zero_mul]

/-- A Cartesian derivative acts on the coefficient and on each of the two angular phases. -/
theorem stationAngularWave_partial {ι : Type} [Fintype ι] {A : Function3}
    (hA : ContDiff ℝ ∞ A) (hs : ∀ x ∈ tsupport A, x 0 ≠ 0) (p : ℝ)
    (m : ι → ℕ × ℕ) (θ a : ι → ℝ) (j : Axis) :
    partialD (stationAngularWave A p m θ a) j =
      stationAngularWave (partialD A j) p m θ a +
      stationAngularWave (fun x => A x * partialD (fun y => stationAngularCoord y 1) j x)
        p m (fun i => θ i + Real.pi/2) (fun i => a i * (p * ((m i).1 : ℝ))) +
      stationAngularWave (fun x => A x * partialD (fun y => stationAngularCoord y 2) j x)
        p m (fun i => θ i + Real.pi/2) (fun i => a i * (p * ((m i).2 : ℝ))) := by
  funext x
  simp only [wave_eq_sum, Pi.add_apply]
  by_cases hx : x ∈ tsupport A
  · let F (i : ι) := stationAngularOsc (p * ((m i).1 : ℝ)) (p * ((m i).2 : ℝ)) (θ i)
    let G (i : ι) :=
      stationAngularOsc (p * ((m i).1 : ℝ)) (p * ((m i).2 : ℝ)) (θ i + Real.pi/2)
    let d₁ := partialD (fun y => stationAngularCoord y 1) j x
    let d₂ := partialD (fun y => stationAngularCoord y 2) j x
    let b₁ (i : ι) := a i * (p * ((m i).1 : ℝ))
    let b₂ (i : ι) := a i * (p * ((m i).2 : ℝ))
    change partialD (fun y => A y * ∑ i, a i * F i y) j x =
      partialD A j x * (∑ i, a i * F i x) +
      A x * d₁ * (∑ i, b₁ i * G i x) + A x * d₂ * (∑ i, b₂ i * G i x)
    have hTerm (i : ι) : DifferentiableAt ℝ (fun y => a i * F i y) x := by
      have hOsc : ContDiffAt ℝ ∞ (F i) x := osc_smooth (hs x hx) _ _ _
      exact (hOsc.differentiableAt (by simp)).const_mul (a i)
    have hSum : DifferentiableAt ℝ (fun y => ∑ i, a i * F i y) x :=
      DifferentiableAt.fun_sum fun i _ => hTerm i
    rw [QG.Geometry.partialD_mul (hA.contDiffAt.differentiableAt (by simp)) hSum j,
      QG.Geometry.partialD_sum Finset.univ (fun i _ => hTerm i) j]
    have hEach (i : ι) : partialD (fun y => a i * F i y) j x =
        (b₁ i * G i x) * d₁ + (b₂ i * G i x) * d₂ := by
      rw [QG.Geometry.partialD_scale]
      change a i * partialD (F i) j x = _
      simp only [F, osc_partial (hs x hx), G, b₁, b₂, d₁, d₂]
      ring
    simp_rw [hEach]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  · have hZero : A =ᶠ[𝓝 x] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hx
    have hWave : (fun y => A y * ∑ i, a i * stationAngularOsc
        (p * ((m i).1 : ℝ)) (p * ((m i).2 : ℝ)) (θ i) y) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [hZero] with y hy
      rw [hy, zero_mul]
    simp only [partialD, hWave.fderiv_eq (𝕜 := ℝ), hZero.fderiv_eq (𝕜 := ℝ), fderiv_const_apply,
      hZero.eq_of_nhds, zero_apply, zero_mul, add_zero]

/-- Multiplication by the coefficient also smooths each angular phase derivative across the chart boundary. -/
theorem stationAngularCoord_mul_smooth {A : Function3} (hA : ContDiff ℝ ∞ A)
    (hs : ∀ x ∈ tsupport A, x 0 ≠ 0) (i j : Axis) :
    ContDiff ℝ ∞ (fun x => A x * partialD (fun y => stationAngularCoord y i) j x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport A
  · exact hA.contDiffAt.mul (((coord_smooth (hs x hx) i).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const)
  · have hConst : ContDiffAt ℝ ∞ (fun _ : Space3 => (0 : ℝ)) x := contDiffAt_const
    apply hConst.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [hy, Pi.zero_apply, zero_mul]

end QG.Scalar.Measurements.Stations
