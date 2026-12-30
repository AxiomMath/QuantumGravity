import QG.Geometry.Hamiltonian.ProjectedForce
import QG.Scalar.Fields.Returns.Laws.ScalarPulseMomentum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Complementary real scalar carrier waves synthesize a positive tensor dyad. -/

noncomputable section
open Filter
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields
open ScalarModel QG.Geometry

private def scalarCarrierPhase (s : ℝ) (ξ : Space3) : Space3 →L[ℝ] ℝ :=
  s • innerSL ℝ ξ

private theorem scalarCarrierPhase_axis (s : ℝ) (ξ : Space3) (i : Axis) :
    scalarCarrierPhase s ξ (axis i) = s * ξ i := by
  change s * ⟪ξ, axis i⟫_ℝ = _
  rw [real_inner_comm, axis, EuclideanSpace.inner_single_left]
  simp

private def scalarCarrierWave (trig : ℝ → ℝ) (ht : ContDiff ℝ ∞ trig)
    (s : ℝ) (ξ : Space3) (u : Test) (hu : HasCompactSupport (u : Space3 → ℝ)) : Test :=
  ((hu.mul_left (f := fun x => s⁻¹ * trig (scalarCarrierPhase s ξ x))).toSchwartzMap
    ((contDiff_const.mul (ht.comp (scalarCarrierPhase s ξ).contDiff)).mul (u.smooth _)))

private def scalarCosineWave (s : ℝ) (ξ : Space3) (u : Test)
    (hu : HasCompactSupport (u : Space3 → ℝ)) : Test :=
  scalarCarrierWave Real.cos Real.contDiff_cos s ξ u hu

private def scalarSineWave (s : ℝ) (ξ : Space3) (u : Test)
    (hu : HasCompactSupport (u : Space3 → ℝ)) : Test :=
  scalarCarrierWave Real.sin Real.contDiff_sin s ξ u hu

private theorem scalarCosineWave_gradient {s : ℝ} (hs : s ≠ 0) (ξ : Space3) (u : Test)
    (hu : HasCompactSupport (u : Space3 → ℝ)) (i : Axis) (x : Space3) :
    partialD (scalarCosineWave s ξ u hu) i x =
      Real.cos (scalarCarrierPhase s ξ x) * (s⁻¹ * partialD u i x) -
        Real.sin (scalarCarrierPhase s ξ x) * (u x * ξ i) := by
  have h := (((scalarCarrierPhase s ξ).hasFDerivAt (x := x)).cos.const_mul s⁻¹).mul
    (u.differentiable x).hasFDerivAt
  change fderiv ℝ ((fun z => s⁻¹ * Real.cos (scalarCarrierPhase s ξ z)) * (u : Space3 → ℝ)) x (axis i) = _
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    scalarCarrierPhase_axis, partialD]
  field_simp [hs]
  ring

private theorem scalarSineWave_gradient {s : ℝ} (hs : s ≠ 0) (ξ : Space3) (u : Test)
    (hu : HasCompactSupport (u : Space3 → ℝ)) (i : Axis) (x : Space3) :
    partialD (scalarSineWave s ξ u hu) i x =
      Real.sin (scalarCarrierPhase s ξ x) * (s⁻¹ * partialD u i x) +
        Real.cos (scalarCarrierPhase s ξ x) * (u x * ξ i) := by
  have h := (((scalarCarrierPhase s ξ).hasFDerivAt (x := x)).sin.const_mul s⁻¹).mul
    (u.differentiable x).hasFDerivAt
  change fderiv ℝ ((fun z => s⁻¹ * Real.sin (scalarCarrierPhase s ξ z)) * (u : Space3 → ℝ)) x (axis i) = _
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    scalarCarrierPhase_axis, partialD]
  field_simp [hs]

/-- The tensor with pointwise entries `u(x)² ξᵢ ξⱼ`. -/
def scalarEnvelopeDyad (u : Test) (ξ : Space3) : TensorTest :=
  fun i j => (ξ i * ξ j) • multiplyTest u u

private theorem complementary_gradient_outer {s : ℝ} (hs : s ≠ 0) (ξ : Space3) (u : Test)
    (hu : HasCompactSupport (u : Space3 → ℝ)) :
    gradientOuter (scalarCosineWave s ξ u hu) (scalarCosineWave s ξ u hu) +
        gradientOuter (scalarSineWave s ξ u hu) (scalarSineWave s ξ u hu) =
      scalarEnvelopeDyad u ξ + (s⁻¹ ^ 2 : ℝ) • gradientOuter u u := by
  funext i j
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, add_apply, smul_apply, smul_eq_mul,
    scalarEnvelopeDyad, gradientOuter, multiplyTest_apply, testD_apply,
    scalarCosineWave_gradient hs, scalarSineWave_gradient hs]
  let θ := scalarCarrierPhase s ξ x
  change
    (Real.cos θ * (s⁻¹ * partialD u i x) - Real.sin θ * (u x * ξ i)) *
      (Real.cos θ * (s⁻¹ * partialD u j x) - Real.sin θ * (u x * ξ j)) +
    (Real.sin θ * (s⁻¹ * partialD u i x) + Real.cos θ * (u x * ξ i)) *
      (Real.sin θ * (s⁻¹ * partialD u j x) + Real.cos θ * (u x * ξ j)) = _
  linear_combination
    ((s⁻¹ * partialD u i x) * (s⁻¹ * partialD u j x) + (u x * ξ i) * (u x * ξ j)) *
      Real.sin_sq_add_cos_sq θ

/-- A positive envelope dyad, projected to spatial TT momentum, is a norm
limit of the two complementary scalar configuration stresses. -/
theorem complementary_scalarForce_tendsto (c : Constants) (ξ : Space3) (u : Test)
    (hu : HasCompactSupport (u : Space3 → ℝ)) :
    ∃ f g : ℕ → Test, Tendsto (fun n => scalarForce c (f n) + scalarForce c (g n)) atTop
      (𝓝 ((c.kappa / 2) • spatialTT.starProjection (tensorL2 (scalarEnvelopeDyad u ξ)))) := by
  let R (n : ℕ) : ℝ := (n : ℝ) + 1
  let A : TensorTest →L[ℝ] TensorL2 := (c.kappa / 2) • (spatialTT.starProjection ∘L tensorL2)
  have hR : Tendsto R atTop atTop := by
    simpa only [Function.comp_def, R, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1) :
        Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop)
  have hzero : Tendsto (fun n => (R n)⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_pow (by decide : 2 ≠ 0)] using (tendsto_inv_atTop_zero.comp hR).pow 2
  refine ⟨(fun n => scalarCosineWave (R n) ξ u hu), (fun n => scalarSineWave (R n) ξ u hu), ?_⟩
  have heq (n : ℕ) : scalarForce c (scalarCosineWave (R n) ξ u hu) +
      scalarForce c (scalarSineWave (R n) ξ u hu) =
        A (scalarEnvelopeDyad u ξ) + (R n)⁻¹ ^ 2 • scalarForce c u := by
    change A (gradientOuter _ _) + A (gradientOuter _ _) = _
    rw [← map_add, complementary_gradient_outer (show R n ≠ 0 by dsimp [R]; positivity),
      map_add, map_smul]
    rfl
  change Tendsto _ atTop (𝓝 (A (scalarEnvelopeDyad u ξ)))
  simpa only [heq, zero_smul, add_zero] using tendsto_const_nhds.add (hzero.smul_const (scalarForce c u))

end QG.Scalar.Fields
