import QG.Scalar.Measurements.Stations.AngularModes.StationAngularDifferentiate
import QG.Scalar.Measurements.Area.Focusing.AngularGreen

/-! Arbitrary-order decay in the azimuthal frequency by rotation on the unit sphere. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open private rotationDeriv rotationDeriv_mul rotationDeriv_smooth rotationDeriv_solid_integral
  solid_continuous_integrable from QG.Scalar.Measurements.Area.Focusing.AngularGreen

private def angularFrequency (l u : ℝ) : Space3 →L[ℝ] ℝ :=
  l • EuclideanSpace.proj 1 + u • EuclideanSpace.proj 2

open private osc_smooth from QG.Scalar.Measurements.Stations.AngularModes.StationAngularDifferentiate

/-- Multiplying by a smooth amplitude supported in the smooth coordinate locus
gives a smooth ambient function. -/
theorem stationAngularOsc_smooth {A : Function3} (hA : ContDiff ℝ ∞ A)
    (hs : ∀ x ∈ tsupport A, x 0 ≠ 0) (l u θ : ℝ) :
    ContDiff ℝ ∞ (fun x => A x * stationAngularOsc l u θ x) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ tsupport A
  · exact hA.contDiffAt.mul (osc_smooth (hs x hx) l u θ)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp only [Pi.zero_apply] at hy
    simp only [hy, zero_mul]

private theorem rotationDeriv_smooth_infty {A : Function3} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (rotationDeriv 0 1 A) :=
  contDiff_infty.mpr fun n => rotationDeriv_smooth (contDiff_infty.mp hA (n + 1)) 0 1

private theorem rotationDeriv_support (A : Function3) :
    tsupport (rotationDeriv 0 1 A) ⊆ tsupport A := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport A)
  by_contra h
  exact hx (by simp [rotationDeriv, partialD, fderiv_of_notMem_tsupport ℝ h])

private theorem rotationDeriv_angularOsc {x : Space3} (hx : x 0 ≠ 0) (l u θ : ℝ) :
    rotationDeriv 0 1 (stationAngularOsc l u (θ - Real.pi / 2)) x =
      u * stationAngularOsc l u θ x := by
  let L := angularFrequency l u
  let q := stationAngularCoord x
  let f : Function3 := fun q => Real.cos (L q + (θ - Real.pi / 2))
  have hfd := ((L.hasFDerivAt (x := q)).add_const (θ - Real.pi / 2)).cos
  change rotationDeriv 0 1 (f ∘ stationAngularCoord) x = _
  rw [rotationDeriv, stationAngularCoord_rotation hx f hfd.differentiableAt]
  have hAxis : L (axis 2) = u := by
    simp [L, angularFrequency, axis, EuclideanSpace.proj]
  have hAngle : L q + (θ - Real.pi / 2) = L q + θ - Real.pi / 2 := by ring
  change (fderiv ℝ (fun q => Real.cos (L q + (θ - Real.pi / 2))) q) (axis 2) =
    u * Real.cos (L q + θ)
  rw [hfd.fderiv, smul_apply, smul_eq_mul, hAxis, hAngle,
    Real.sin_sub_pi_div_two, neg_neg, mul_comm]

private theorem stationAngularOsc_parts {A : Function3} (hA : ContDiff ℝ ∞ A)
    (hs : ∀ x ∈ tsupport A, x 0 ≠ 0) (l u θ : ℝ) :
    u * (∫ n : Angle, A n.val * stationAngularOsc l u θ n.val ∂solid) =
      -(∫ n : Angle, rotationDeriv 0 1 A n.val *
        stationAngularOsc l u (θ - Real.pi / 2) n.val ∂solid) := by
  let g := stationAngularOsc l u (θ - Real.pi / 2)
  have hProduct : ContDiff ℝ ∞ (fun x => A x * g x) :=
    stationAngularOsc_smooth hA hs l u _
  have hDerivative (x : Space3) : rotationDeriv 0 1 (fun y => A y * g y) x =
      rotationDeriv 0 1 A x * g x + u * (A x * stationAngularOsc l u θ x) := by
    by_cases hx : x ∈ tsupport A
    · have hdiff := (osc_smooth (hs x hx) l u (θ - Real.pi / 2)).differentiableAt
        (by simp)
      rw [rotationDeriv_mul 0 1 (hA.differentiable (by simp) x) hdiff,
        rotationDeriv_angularOsc (hs x hx) l u θ]
      ring
    · have hProd : x ∉ tsupport (fun y => A y * g y) :=
        fun h => hx (tsupport_mul_subset_left h)
      have hZero : A x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
      simp [rotationDeriv, partialD, fderiv_of_notMem_tsupport ℝ hProd,
        fderiv_of_notMem_tsupport ℝ hx, hZero]
  have hFirst : Integrable (fun n : Angle => rotationDeriv 0 1 A n.val * g n.val) solid :=
    solid_continuous_integrable
      (stationAngularOsc_smooth (rotationDeriv_smooth_infty hA)
        (fun x hx => hs x (rotationDeriv_support A hx)) l u _).continuous
  have hSecond : Integrable (fun n : Angle => u * (A n.val * stationAngularOsc l u θ n.val)) solid :=
    (solid_continuous_integrable (stationAngularOsc_smooth hA hs l u θ).continuous).const_mul u
  have hZero := rotationDeriv_solid_integral (hProduct.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) 0 1
  simp_rw [hDerivative] at hZero
  rw [integral_add hFirst hSecond, integral_const_mul] at hZero
  linarith only [hZero]

/-- The solid-angle integral decays to every order in the azimuthal frequency,
uniformly in the height frequency and phase. -/
theorem stationAngularOsc_decay {A : Function3} (hA : ContDiff ℝ ∞ A)
    (hs : ∀ x ∈ tsupport A, x 0 ≠ 0) (r : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ l u θ : ℝ,
      |u| ^ r * |∫ n : Angle, A n.val * stationAngularOsc l u θ n.val ∂solid| ≤ C := by
  induction r generalizing A with
  | zero =>
    refine ⟨∫ n : Angle, |A n.val| ∂solid, integral_nonneg (fun _ => abs_nonneg _), ?_⟩
    intro l u θ
    rw [pow_zero, one_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono
      (solid_continuous_integrable (stationAngularOsc_smooth hA hs l u θ).continuous.abs)
      (solid_continuous_integrable hA.continuous.abs) fun n => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  | succ r ih =>
    obtain ⟨C, hC, hBound⟩ := ih (rotationDeriv_smooth_infty hA)
      (fun x hx => hs x (rotationDeriv_support A hx))
    refine ⟨C, hC, fun l u θ => ?_⟩
    calc
      _ = |u| ^ r * |u * (∫ n : Angle, A n.val * stationAngularOsc l u θ n.val ∂solid)| := by
        rw [pow_succ, abs_mul, mul_assoc]
      _ ≤ C := by
        rw [stationAngularOsc_parts hA hs, abs_neg]
        exact hBound l u (θ - Real.pi / 2)

end QG.Scalar.Measurements.Stations
