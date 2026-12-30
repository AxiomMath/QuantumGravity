import QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarTipRim

/-! First-jet control of the charge on shrinking cuts of a Cartesian radial graph. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.Scalar.Fields
open QG.Geometry (UnitSphere surfaceFlux normalComponent)
open scoped Topology

namespace QG.Scalar.Laboratory

open private abs_mul_le_of_bounds from QG.Scalar.Measurements.NullFaces.Charts.FaceKomarFirstJet
open private seedKomar_norm_on_sphere from QG.Scalar.Measurements.NullFaces.Curvature.SeedKomarGraphCuts

set_option autoImplicit false

private theorem seedKomarGraph_abs_le {T : ℝ → ℝ} {K : Index → Index → Function4}
    {r M : ℝ} (hr : 0 < r)
    (hK : ∀ (n : UnitSphere) (i : Axis), |K 0 i.succ (T r,r • n.val)| ≤ M) :
    |seedKomarGraphCharge (fun y => T ‖y‖) K r| ≤ r ^ 2 * (3 * M * solid.real univ) := by
  let f : UnitSphere → ℝ := fun n => ∑ i : Axis, n.val i * K 0 i.succ (T r,r • n.val)
  have hf (n : UnitSphere) : ‖f n‖ ≤ 3 * M := by
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Axis, 1 * M := Finset.sum_le_sum fun i _ => by
        have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
        have hi : |n.val i| ≤ 1 := by
          simpa only [Real.norm_eq_abs, hn] using PiLp.norm_apply_le n.val i
        exact abs_mul_le_of_bounds hi (hK n i)
      _ = _ := by simp
  have hEq : seedKomarGraphCharge (fun y => T ‖y‖) K r = r ^ 2 * ∫ n, f n ∂solid := by
    simp only [seedKomarGraphCharge, surfaceFlux, normalComponent, seedKomar_norm_on_sphere r hr, f]
    rfl
  let : IsFiniteMeasure solid := by unfold solid; infer_instance
  rw [hEq, abs_mul, abs_of_nonneg (sq_nonneg r)]
  exact mul_le_mul_of_nonneg_left (by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (μ := solid) (f := f) (Eventually.of_forall hf)) (sq_nonneg r)

/-- Cartesian background quantities entering the Komar estimate at one point. -/
structure SeedKomarBackgroundBounds (g : Metric4) (φ : Function4) (p : Four) (B : ℝ) : Prop where
  volume : |massElement (g p)| ≤ B
  inverse : ∀ i j, |(g p)⁻¹ i j| ≤ B
  metricDerivative : ∀ i j k, |d4 (fun q => g q i j) k p| ≤ B
  scalarDerivative : ∀ i, |d4 φ i p| ≤ B
  differentiable : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) p
  determinant : (g p).det < 0

/-- Cartesian perturbation quantities entering the Komar estimate at one point. -/
structure SeedKomarPerturbationBounds (u : Source) (p : Four) (H DH : ℝ) : Prop where
  metric : ∀ i j, |u.1 p i j| ≤ H
  metricDerivative : ∀ i j k, |d4 (fun q => u.1 q i j) k p| ≤ DH
  scalar : |u.2 p| ≤ H
  differentiable : ∀ i j, DifferentiableAt ℝ (fun q => u.1 q i j) p
  symmetric : (u.1 p).IsSymm

/-- Cartesian displacement quantities entering the Komar estimate at one point. -/
structure SeedKomarDisplacementBounds (X : Four → Four) (p : Four) (M : ℝ) : Prop where
  value : ∀ i, |at4 (X p) i| ≤ M
  derivative : ∀ i j, |d4 (fun q => at4 (X q) j) i p| ≤ M

/-- The cut measure supplies two powers of the ADM radius. A perturbation jet with
one inverse power therefore gives an inner charge bounded by a constant times the radius,
uniformly over the shrinking positive cuts. -/
theorem seedKomarGraphCharge_tendsto_zero
    {c : Constants} {g : Metric4} {φ : Function4} {u : Source} {X : Four → Four}
    {T : ℝ → ℝ} {B H M : ℝ} (hB : 1 ≤ B) (hγ : |c.gamma⁻¹| ≤ B)
    (hH : 0 ≤ H) (hM : 0 ≤ M)
    (hbg : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ n : UnitSphere,
      SeedKomarBackgroundBounds g φ (T r,r • n.val) B)
    (hu : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ n : UnitSphere,
      SeedKomarPerturbationBounds u (T r,r • n.val) H (H/r))
    (hX : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ n : UnitSphere,
      SeedKomarDisplacementBounds X (T r,r • n.val) M) :
    Tendsto (seedKomarGraphCharge (fun y => T ‖y‖) (faceKomarCutDensity c g φ u X))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let C := 14000 * B ^ 6 * (4 * M * H)
  let L := 3 * C * solid.real univ
  have hPos : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hSmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Iio (1 : ℝ) :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hCut : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      |seedKomarGraphCharge (fun y => T ‖y‖) (faceKomarCutDensity c g φ u X) r| ≤ L * r := by
    filter_upwards [hbg,hu,hX,hPos,hSmall] with r hbg hu hX hr hSmall
    have hr₀ : 0 < r := hr
    have hr₁ : r ≤ 1 := le_of_lt hSmall
    have hHr : H ≤ H/r := (le_div_iff₀ hr₀).2 (by nlinarith [mul_nonneg hH (sub_nonneg.mpr hr₁)])
    have hK (n : UnitSphere) (i : Axis) :
        |faceKomarCutDensity c g φ u X 0 i.succ (T r,r • n.val)| ≤ C/r := by
      have hG := hbg n
      have hU := hu n
      have hD := hX n
      refine (faceKomarCutDensity_abs_le hB hγ hG.volume hG.inverse hG.metricDerivative
        hG.scalarDerivative hD.value hD.derivative hU.metric hU.metricDerivative hU.scalar
        hG.differentiable hU.differentiable hU.symmetric hG.determinant 0 i.succ).trans ?_
      calc
        _ ≤ 14000 * B ^ 6 * (M * (H/r + H/r + H/r) + M * (H/r)) := by gcongr
        _ = C/r := by unfold C; ring
    refine (seedKomarGraph_abs_le hr₀ hK).trans_eq ?_
    dsimp [L]
    field_simp
  have hL : Tendsto (fun r : ℝ => L * r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hr : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hr.const_mul L
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero, Real.norm_eq_abs]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hCut hL

end QG.Scalar.Laboratory
