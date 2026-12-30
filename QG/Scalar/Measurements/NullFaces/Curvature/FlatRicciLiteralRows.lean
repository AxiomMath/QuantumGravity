import QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization

/-! Radial normalization of the two projected vacuum constraints. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatRicci_row_contDiffAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization
open private sphereGradient_component_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection

set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- The unweighted solid-angle vector projection. -/
def flatRicciVectorMoment (H : Harmonics) (j : ModeIndex) (m : Vector3) : ℝ :=
  ∫ n : Angle, ∑ i : Axis, m i n.val * sphereGradient (H.atMode j) n.val i ∂solid

private theorem flatRicciVectorMoment_integrable (H : Harmonics) (j : ModeIndex) {m : Vector3}
    (hm : ∀ (n : Angle) (i : Axis), ContinuousAt (m i) n.val) :
    Integrable (fun n : Angle => ∑ i : Axis, m i n.val *
      sphereGradient (H.atMode j) n.val i) solid := by
  refine integrable_finsetSum _ fun i _ => flatFace_integrableSphere_of_continuousAt
    (f := fun n => m i n * sphereGradient (H.atMode j) n i) fun n => ?_
  have hn : n.val ≠ 0 :=
    norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero)
  exact (hm n i).mul ((sphereGradient_component_smooth (H.smooth j.degree j.component 4) i hn).continuousAt)

private theorem flatRicciVectorMoment_linear (H : Harmonics) (j : ModeIndex) {m v : Vector3}
    (hm : ∀ (n : Angle) (i : Axis), ContinuousAt (m i) n.val)
    (hv : ∀ (n : Angle) (i : Axis), ContinuousAt (v i) n.val) (a b : ℝ) :
    flatRicciVectorMoment H j (fun i n => a*m i n+b*v i n) =
      a*flatRicciVectorMoment H j m + b*flatRicciVectorMoment H j v := by
  have he (n : Angle) :
      (∑ i : Axis, (a*m i n.val+b*v i n.val) * sphereGradient (H.atMode j) n.val i) =
        a*(∑ i : Axis, m i n.val * sphereGradient (H.atMode j) n.val i) +
          b*(∑ i : Axis, v i n.val * sphereGradient (H.atMode j) n.val i) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold flatRicciVectorMoment
  rw [integral_congr_ae (.of_forall he),integral_add
    ((flatRicciVectorMoment_integrable H j hm).const_mul _)
    ((flatRicciVectorMoment_integrable H j hv).const_mul _),integral_const_mul,integral_const_mul]

private theorem flatRicci_readScalar_linear (H : Harmonics) (j : ModeIndex) {f g : Function3}
    (hf : ∀ n : Angle, ContinuousAt f n.val) (hg : ∀ n : Angle, ContinuousAt g n.val) (a b : ℝ) :
    readScalar H j (fun n => a*f n+b*g n) =
      a*readScalar H j f + b*readScalar H j g := by
  have hY (n : Angle) : ContinuousAt (H.atMode j) n.val :=
    (H.smooth j.degree j.component 0).continuous.continuousAt
  have hf' : Integrable (fun n : Angle => a*(f n.val*H.atMode j n.val)) solid :=
    (flatFace_integrableSphere_of_continuousAt (fun n => (hf n).mul (hY n))).const_mul _
  have hg' : Integrable (fun n : Angle => b*(g n.val*H.atMode j n.val)) solid :=
    (flatFace_integrableSphere_of_continuousAt (fun n => (hg n).mul (hY n))).const_mul _
  unfold readScalar
  rw [integral_congr_ae (.of_forall fun n => show _ =
    a*(f n.val*H.atMode j n.val)+b*(g n.val*H.atMode j n.val) by ring),
    integral_add hf' hg',integral_const_mul,integral_const_mul]

section

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {b : ℝ}
variable (D : QG.Canonical.Null.Diamond e b (0 : Label)) (v : Metric4) (r : ℝ)

/-- The derivative of the regular mixed flux r²(rm′−m) on a fixed cut. -/
def flatRicciMixedFlux (i : Axis) (n : Space3) : ℝ :=
  r^3 * flatRicciCutDerivative (flatRicciCutDerivative (flatRicciShift D v i)) ((0,r),n) +
    2*r^2 * flatRicciCutDerivative (flatRicciShift D v i) ((0,r),n) - 2*r*flatRicciShift D v i ((0,r),n)

/-- The mixed term in the trace row in terms of the unit-radius shift. -/
def flatRicciTraceFlux (i : Axis) (n : Space3) : ℝ :=
  r * flatRicciCutDerivative (flatRicciShift D v i) ((0,r),n) + 3*flatRicciShift D v i ((0,r),n)

/-- Scalar derivative in the trace row, using the constant lapse on each ray. -/
def flatRicciTraceDerivative (n : Space3) : ℝ :=
  flatRicciClock D v ((0,r),n) - flatRicciLapse D v ((0,r),n) +
    r * flatRicciCutDerivative (flatRicciClock D v) ((0,r),n)

end

/-- The exact two radial row hypotheses follow from the two projected
equations with the literal angular fields and fluxes. -/
theorem flatRicci_literalRows_of_projected {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} (D : QG.Canonical.Null.Diamond e b (0 : Label))
    (v : Source) (H : Harmonics) (j : ModeIndex) (hj : 2 ≤ j.degree)
    {r : ℝ} (hr : r ≠ 0) (hp : (0,r) ∈ D.patch)
    (hv : ∀ᶠ s in 𝓝 r, ∀ n : Angle, ContDiffAt ℝ 2 v.1 (radialMap D.q (0,s) n.val))
    (hB : ∀ (n : Angle) (i k : Axis), DifferentiableAt ℝ
      (fun q => flatRicciNormalizedBlock D v.1 q i k) ((0,r),n.val)) :
    let W := flatFacePolarMetricRows D H j v.1
    let L (s : ℝ) := (W s).1
    let M (s : ℝ) := (W s).2.1
    let U (s : ℝ) := M s/s
    let V (s : ℝ) := s*((W s).2.2-L s)
    let Q := flatFacePolarMetricQ M
    let a := angular j
    let X (s : ℝ) := QG.Canonical.Null.rawEven D H v j s 0/(polarA c a*s)
    let B (n : Space3) := flatRicciNormalizedBlock D v.1 ((0,r),n)
    let B₁ (n : Space3) := Matrix.of fun i k =>
      flatRicciCutDerivative (fun q => flatRicciNormalizedBlock D v.1 q i k) ((0,r),n)
    HasDerivAt L 0 r →
    flatRicciVectorMoment H j (flatRicciMixedFlux D v.1 r) =
      -(2*r*a*L r) + r^2*(∫ n : Angle, dot3 (B₁ n.val) (sphereHess (H.atMode j) n.val) ∂solid) →
    2 * readScalar H j (flatRicciTraceDerivative D v.1 r) =
      (2+a)*L r + (∫ n : Angle, dot3 (B n.val) (sphereHess (H.atMode j) n.val) ∂solid) -
        flatRicciVectorMoment H j (flatRicciTraceFlux D v.1 r) →
    HasDerivAt Q (-2*r*L r+(a-2)*r^2*deriv X r) r ∧
    HasDerivAt V (((2+a)*L r+a*(a-2)*X r-a*(4*r^3*U r+Q r)/r^2)/2) r := by
  intro W L M U V Q a X B B₁ hL hMix hTrace
  have hj' : (2 : ℝ) ≤ j.degree := by exact_mod_cast hj
  have ha : 6 ≤ a := by
    dsimp [a,angular]
    nlinarith [mul_nonneg (sub_nonneg.mpr hj') (show 0 ≤ (j.degree : ℝ)+3 by positivity)]
  have ha₀ : a ≠ 0 := by linarith
  have ha₂ : a*(a-2) ≠ 0 := mul_ne_zero ha₀ (by linarith)
  let m (i : Axis) (n : Space3) := flatRicciShift D v.1 i ((0,r),n)
  let m₁ (i : Axis) (n : Space3) := flatRicciCutDerivative (flatRicciShift D v.1 i) ((0,r),n)
  let m₂ (i : Axis) (n : Space3) :=
    flatRicciCutDerivative (flatRicciCutDerivative (flatRicciShift D v.1 i)) ((0,r),n)
  have hm (i : Axis) (n : Angle) : ContDiffAt ℝ 2 (flatRicciShift D v.1 i) ((0,r),n.val) :=
    (flatRicci_row_contDiffAt D v.1 hp (hv.self_of_nhds n)).2.2 i
  have hLine (n : Angle) : ContinuousAt (fun y : Space3 => (((0,r) : QuotientPoint),y)) n.val :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hcm (n : Angle) (i : Axis) : ContinuousAt (m i) n.val := (hm i n).continuousAt.comp (hLine n)
  have hm₁ (i : Axis) (n : Angle) :
      ContDiffAt ℝ 1 (flatRicciCutDerivative (flatRicciShift D v.1 i)) ((0,r),n.val) :=
    ((hm i n).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hcm₁ (n : Angle) (i : Axis) : ContinuousAt (m₁ i) n.val :=
    (hm₁ i n).continuousAt.comp (hLine n)
  have hcm₂ (n : Angle) (i : Axis) : ContinuousAt (m₂ i) n.val :=
    ((((hm₁ i n).fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt).comp
      (hLine n)
  have ⟨hM₁,hM₂⟩ := flatRicci_literalShift_derivatives D v.1 H j hp hv
  change HasDerivAt M (flatRicciVectorMoment H j m₁/a) r at hM₁
  change HasDerivAt (deriv M) (flatRicciVectorMoment H j m₂/a) r at hM₂
  have hM₀ : flatRicciVectorMoment H j m = a*M r := by
    have hmEq : M r = flatRicciVectorMoment H j m/a := by
      change -(∫ n : Angle, ∑ i : Axis, _ ∂solid)/a = _
      congr 1
      rw [← integral_neg]
      exact integral_congr_ae (.of_forall fun n => by
        simp only [m,flatRicciShift,neg_mul,Finset.sum_neg_distrib])
    rw [hmEq]
    field_simp [ha₀]
  have hM₁' : flatRicciVectorMoment H j m₁ = a*deriv M r := by rw [hM₁.deriv]; field_simp [ha₀]
  have hM₂' : flatRicciVectorMoment H j m₂ = a*deriv (deriv M) r := by rw [hM₂.deriv]; field_simp [ha₀]
  have hQ : HasDerivAt Q (r^3*deriv (deriv M) r+2*r^2*deriv M r-2*r*M r) r := by
    have h := (((hasDerivAt_id' r).pow 2).mul
      (((hasDerivAt_id' r).mul hM₂.differentiableAt.hasDerivAt).sub hM₁.differentiableAt.hasDerivAt))
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply,Pi.pow_apply,Pi.mul_apply]
    ring
  have hBlock₁ := flatRicci_block_derivative_read D v H j hj hr hp
    (fun n => (hv.self_of_nhds n).of_le (by decide)) hB
  change HasDerivAt (fun s => (a*(a-2))*X s) _ r at hBlock₁
  have hX : HasDerivAt X ((a*(a-2))⁻¹ *
      (∫ n : Angle, dot3 (B₁ n.val) (sphereHess (H.atMode j) n.val) ∂solid)) r := by
    refine (hBlock₁.const_mul ((a*(a-2))⁻¹)).congr_of_eventuallyEq (.of_forall fun s => ?_)
    change X s = (a*(a-2))⁻¹*((a*(a-2))*X s)
    rw [← mul_assoc,inv_mul_cancel₀ ha₂,one_mul]
  have hBlockRead :
      (∫ n : Angle, dot3 (B₁ n.val) (sphereHess (H.atMode j) n.val) ∂solid) =
        (a*(a-2))*deriv X r := by rw [hX.deriv,← mul_assoc,mul_inv_cancel₀ ha₂,one_mul]
  have hBRead :
      (∫ n : Angle, dot3 (B n.val) (sphereHess (H.atMode j) n.val) ∂solid) = (a*(a-2))*X r :=
    flatRicci_normalizedBlock_read D v H j hj hr
  have hFlux : flatRicciVectorMoment H j (flatRicciTraceFlux D v.1 r) =
      a*(r*deriv M r+3*M r) := by
    change flatRicciVectorMoment H j (fun i n => r*m₁ i n + 3*m i n) = _
    rw [flatRicciVectorMoment_linear H j hcm₁ hcm,hM₁',hM₀]
    ring
  have hMixed : flatRicciVectorMoment H j (flatRicciMixedFlux D v.1 r) =
      a*(r^3*deriv (deriv M) r+2*r^2*deriv M r-2*r*M r) := by
    let f (i : Axis) (n : Space3) := r^3*m₂ i n+2*r^2*m₁ i n
    have hcf (n : Angle) (i : Axis) : ContinuousAt (f i) n.val :=
      ((hcm₂ n i).const_mul _).add ((hcm₁ n i).const_mul _)
    have he : flatRicciMixedFlux D v.1 r = fun i n => (1 : ℝ)*f i n+(-2*r)*m i n := by
      funext i n
      change f i n - 2*r*m i n = _
      ring
    rw [he,flatRicciVectorMoment_linear H j hcf hcm,
      flatRicciVectorMoment_linear H j hcm₂ hcm₁,hM₂',hM₁',hM₀]
    ring
  refine ⟨hQ.congr_deriv ?_,?_⟩
  · rw [hMixed,hBlockRead] at hMix
    apply (mul_right_inj' ha₀).mp
    linear_combination hMix
  · let t (n : Space3) := flatRicciClock D v.1 ((0,r),n)
    let ℓ (n : Space3) := flatRicciLapse D v.1 ((0,r),n)
    let t₁ (n : Space3) := flatRicciCutDerivative (flatRicciClock D v.1) ((0,r),n)
    let f (n : Space3) := t n - ℓ n
    have hs (n : Angle) := flatRicci_row_contDiffAt D v.1 (p := ((0,r),n.val)) (k := 2) hp (hv.self_of_nhds n)
    have ht (n : Angle) : ContinuousAt t n.val := (hs n).2.1.continuousAt.comp (hLine n)
    have hℓ (n : Angle) : ContinuousAt ℓ n.val := (hs n).1.continuousAt.comp (hLine n)
    have ht₁ (n : Angle) : ContinuousAt t₁ n.val :=
      ((((hs n).2.1.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).continuousAt).comp
        (hLine n)
    have hf (n : Angle) : ContinuousAt f n.val := (ht n).sub (hℓ n)
    have hF : readScalar H j f = (W r).2.2-L r := by
      have he : f = fun n => (1 : ℝ)*t n+(-1 : ℝ)*ℓ n := by funext n; change t n - ℓ n = _; ring
      rw [he,flatRicci_readScalar_linear H j ht hℓ]
      have ht₀ : readScalar H j t = (W r).2.2 := by
        simp only [t,flatRicciClock,flatFacePolarMetricRows,readScalar,W,neg_mul,integral_neg]
      have hℓ₀ : readScalar H j ℓ = L r := by
        simp only [ℓ,flatRicciLapse,flatFacePolarMetricRows,readScalar,W,L,neg_mul,integral_neg]
      rw [ht₀,hℓ₀]
      ring
    have hVRead : readScalar H j (flatRicciTraceDerivative D v.1 r) =
        (W r).2.2-L r+r*readScalar H j t₁ := by
      change readScalar H j (fun n => f n+r*t₁ n) = _
      rw [show (fun n => f n+r*t₁ n) = (fun n => (1:ℝ)*f n+r*t₁ n) by
        funext n
        rw [one_mul]]
      rw [flatRicci_readScalar_linear H j hf ht₁,hF,one_mul]
    have hT := flatRicci_literalClock_derivative D v.1 H j hp
      (fun n => (hv.self_of_nhds n).of_le (by decide))
    change HasDerivAt (fun s => (W s).2.2) (readScalar H j t₁) r at hT
    have hV := (hasDerivAt_id' r).mul (hT.sub hL)
    refine hV.congr_deriv ?_
    have hUQ : (4*r^3*U r+Q r)/r^2 = r*deriv M r+3*M r := by
      change (4*r^3*(M r/r)+r^2*(r*deriv M r-M r))/r^2 = _
      field_simp [hr]
      ring
    rw [mul_div_assoc,hUQ]
    simp only [Pi.sub_apply,one_mul,sub_zero]
    change (W r).2.2-L r+r*readScalar H j t₁ = _
    rw [hVRead,hBRead,hFlux] at hTrace
    linear_combination hTrace / 2

end QG.Scalar.Laboratory
