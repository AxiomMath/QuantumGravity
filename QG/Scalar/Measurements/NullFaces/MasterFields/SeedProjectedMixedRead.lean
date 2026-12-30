import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedClockRead
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedProjectedMixedFields

/-! Differentiation of the shift and trace-free shape reads in the mixed constraint. -/

noncomputable section

open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Canonical.Null (Diamond rawEven)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private flatFace_integrableSphere_of_continuousAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceSphereProjection
open private flatRicci_cutDerivative_hasDerivAt from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciCutSetup
open private flatRicci_cutDerivative_angularProduct from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRowNormalization
open private sphereGradient_component_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardProjectedReads
open private facePolar_sphereHessContDiffAt from QG.Scalar.Measurements.NullFaces.Charts.FlatFacePolarExtension

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x} {z : Label} {b : ℝ}

/-- Differentiate the normalized shift momentum against a fixed angular weight. -/
theorem seedSphere_mixedFluxRead_hasDerivAt (D : Diamond e b z) (j : ModeIndex)
    (v : Metric4) (W : Vector3) {u r : ℝ} (hr : r ≠ 0) (ha : angular j ≠ 0) (hk : D.k (u,r) ≠ 0)
    (hK : DifferentiableAt ℝ (fun s => D.k (u,s)) r)
    (hW : ∀ (n : Angle) (i : Axis), ContDiffAt ℝ 2 (W i) n.val)
    (hm : ∀ᶠ s in 𝓝 r, ∀ n : Angle, ∀ i, ContDiffAt ℝ 2 (seedSphereShift D v i) ((u,s),n.val)) :
    let shift (s : ℝ) := (∫ n : Angle, ∑ i : Axis, seedSphereShift D v i ((u,s),n.val) * W i n.val ∂solid) /
      (s^2 * angular j)
    HasDerivAt (fun s => s^4 * deriv shift s / D.k (u,s))
      (r^2 / angular j * ∫ n : Angle, ∑ i : Axis, seedSphereMixedFluxAt D v (u,r) i n.val * W i n.val ∂solid) r := by
  dsimp only
  let F (p : QuotientPoint × Space3) := ∑ i : Axis, seedSphereShift D v i p * W i p.2
  let M (s : ℝ) := ∫ n : Angle, F ((u,s),n.val) ∂solid
  let shift (s : ℝ) := M s / (s^2 * angular j)
  let F₁ := flatRicciCutDerivative F
  let F₂ := flatRicciCutDerivative F₁
  let I₁ := ∫ n : Angle, F₁ ((u,r),n.val) ∂solid
  let I₂ := ∫ n : Angle, F₂ ((u,r),n.val) ∂solid
  let k (s : ℝ) := D.k (u,s)
  have hSmooth (s : ℝ) (n : Angle)
      (hs : ∀ i, ContDiffAt ℝ 2 (seedSphereShift D v i) ((u,s),n.val)) :
      ContDiffAt ℝ 2 F ((u,s),n.val) :=
    ContDiffAt.sum fun i _ => (hs i).mul ((hW n i).comp ((u,s),n.val) contDiffAt_snd)
  have hG : ∀ᶠ s in 𝓝 r, ∀ n : Angle, ContDiffAt ℝ 2 F ((u,s),n.val) :=
    hm.mono fun s hs n => hSmooth s n (hs n)
  have hM : HasDerivAt M I₁ r := flatRicciCut_integral_hasDerivAt (F := F)
    (fun n => (hG.self_of_nhds n).of_le (by decide))
  have hM₁ : HasDerivAt (deriv M) I₂ r := flatRicciCut_integral_hasDerivAt_deriv (F := F) hG
  let G (s : ℝ) := (s^2*deriv M s-2*s*M s)/(angular j*k s)
  have hGerm : G =ᶠ[𝓝 r] (fun s => s^4*deriv shift s / k s) := by
    filter_upwards [hG.eventually_nhds, eventually_ne_nhds hr, hK.continuousAt.eventually_ne hk] with s hs hs₀ hsK
    have hmS : HasDerivAt M (∫ n : Angle, F₁ ((u,s),n.val) ∂solid) s :=
      flatRicciCut_integral_hasDerivAt (F := F) (fun n => (hs.self_of_nhds n).of_le (by decide))
    have hsM : HasDerivAt shift
        ((deriv M s*(s^2*angular j)-M s*(2*s*angular j))/(s^2*angular j)^2) s := by
      have hd := ((hmS.congr_deriv hmS.deriv.symm).div
        (((hasDerivAt_id' s).pow 2).mul_const (angular j)) (mul_ne_zero (pow_ne_zero 2 hs₀) ha))
      exact hd.congr_deriv (by simp only [Pi.pow_apply]; ring)
    rw [hsM.deriv]
    change (s^2*deriv M s-2*s*M s)/(angular j*k s) = _
    field_simp [hs₀,ha,hsK]
  change DifferentiableAt ℝ k r at hK
  have hkR : k r ≠ 0 := hk
  have hDG := ((((hasDerivAt_id' r).pow 2).mul hM₁).sub
    (((hasDerivAt_id' r).const_mul 2).mul hM)).div
      (hK.hasDerivAt.const_mul (angular j)) (mul_ne_zero ha hk)
  have hD : HasDerivAt G (r^2/angular j *
      ((I₂ - 2*M r/r^2)/k r - deriv k r*(I₁-2*M r/r)/(k r)^2)) r := by
    refine hDG.congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply, Pi.sub_apply,hM.deriv]
    field_simp [hr,ha,hkR]
    ring
  refine (hD.congr_of_eventuallyEq hGerm.symm).congr_deriv ?_
  congr 1
  have hReg (n : Angle) : ContDiffAt ℝ 1 F₁ ((u,r),n.val) :=
    ((hG.self_of_nhds n).fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const
  have hI : Integrable (fun n : Angle => F ((u,r),n.val)) solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      (hG.self_of_nhds n).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
  have hI₁ : Integrable (fun n : Angle => F₁ ((u,r),n.val)) solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      (hReg n).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
  have hI₂ : Integrable (fun n : Angle => F₂ ((u,r),n.val)) solid :=
    flatFace_integrableSphere_of_continuousAt fun n =>
      ((((hReg n).fderiv_right (m := 0) (by decide)).clm_apply contDiffAt_const).continuousAt).comp
        (continuous_const.prodMk continuous_id).continuousAt
  have hPoint (n : Angle) : (∑ i : Axis, seedSphereMixedFluxAt D v (u,r) i n.val *
      W i n.val) =
      (F₂ ((u,r),n.val)-(2/r^2)*F ((u,r),n.val))/k r -
        deriv k r*(F₁ ((u,r),n.val)-(2/r)*F ((u,r),n.val))/(k r)^2 := by
    have hCut (s : ℝ) (hs : ∀ i, ContDiffAt ℝ 2 (seedSphereShift D v i) ((u,s),n.val)) :
        F₁ ((u,s),n.val) = ∑ i : Axis,
          flatRicciCutDerivative (seedSphereShift D v i) ((u,s),n.val) * W i n.val := by
      exact (flatRicci_cutDerivative_hasDerivAt ((hSmooth s n hs).differentiableAt two_ne_zero)).unique
        (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          (flatRicci_cutDerivative_hasDerivAt ((hs i).differentiableAt two_ne_zero)).mul_const (W i n.val))
    have e₁ := hCut r (hm.self_of_nhds n)
    have e₂ : F₂ ((u,r),n.val) = ∑ i : Axis,
        flatRicciCutDerivative (flatRicciCutDerivative (seedSphereShift D v i)) ((u,r),n.val) * W i n.val := by
      apply (flatRicci_cutDerivative_hasDerivAt (hReg n).differentiableAt_one).unique
      have hSum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        (flatRicci_cutDerivative_hasDerivAt ((((hm.self_of_nhds n i).fderiv_right (m := 1) (by decide)).clm_apply
          (contDiffAt_const (c := (((0,1),0) : QuotientPoint × Space3)))).differentiableAt_one)).mul_const (W i n.val)
      exact hSum.congr_of_eventuallyEq (hm.mono fun s hs => hCut s (hs n))
    change _ = (_-(2/r^2)*F ((u,r),n.val))/k r-deriv k r*(_-(2/r)*F ((u,r),n.val))/(k r)^2
    rw [show F₁ ((u,r),n.val) = _ from e₁,show F₂ ((u,r),n.val) = _ from e₂]
    simp only [F,seedSphereMixedFluxAt,k,div_eq_mul_inv,Finset.mul_sum,
      Finset.sum_mul,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [integral_congr_ae (.of_forall hPoint)]
  have hAB : (∫ n : Angle, (F₂ ((u,r),n.val)-(2/r^2)*F ((u,r),n.val))/k r -
      deriv k r*(F₁ ((u,r),n.val)-(2/r)*F ((u,r),n.val))/(k r)^2 ∂solid) =
      (∫ n : Angle, (F₂ ((u,r),n.val)-(2/r^2)*F ((u,r),n.val))/k r ∂solid) -
      ∫ n : Angle, deriv k r*(F₁ ((u,r),n.val)-(2/r)*F ((u,r),n.val))/(k r)^2 ∂solid :=
    integral_sub ((hI₂.sub (hI.const_mul (2/r^2))).div_const (k r))
      (((hI₁.sub (hI.const_mul (2/r))).const_mul (deriv k r)).div_const ((k r)^2))
  rw [hAB]
  simp only [integral_div, integral_const_mul]
  have h2 : (∫ n : Angle, F₂ ((u,r),n.val)-(2/r^2)*F ((u,r),n.val) ∂solid) = I₂-(2/r^2)*M r := by
    exact (integral_sub hI₂ (hI.const_mul (2/r^2))).trans (by rw [integral_const_mul])
  have h1 : (∫ n : Angle, F₁ ((u,r),n.val)-(2/r)*F ((u,r),n.val) ∂solid) = I₁-(2/r)*M r := by
    exact (integral_sub hI₁ (hI.const_mul (2/r))).trans (by rw [integral_const_mul])
  rw [h2,h1]
  change _ = (I₂-(2/r^2)*M r)/k r-deriv k r*(I₁-(2/r)*M r)/(k r)^2
  ring

/-- The true shift momentum has its ordinary derivative given by the
mixed flux of the same field. This identity retains the derivative of k. -/
theorem seedSphere_mixedFlux_hasDerivAt_at (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) {u r : ℝ} (hr : r ≠ 0) (ha : angular j ≠ 0) (hk : D.k (u,r) ≠ 0)
    (hK : DifferentiableAt ℝ (fun s => D.k (u,s)) r)
    (hm : ∀ᶠ s in 𝓝 r, ∀ n : Angle, ∀ i, ContDiffAt ℝ 2 (seedSphereShift D v i) ((u,s),n.val)) :
    let shift (s : ℝ) := (∫ n : Angle, seedSphereShiftRead D H j v ((u,s),n.val) ∂solid) /
      (s^2 * angular j)
    HasDerivAt (fun s => s^4*deriv shift s / D.k (u,s))
      (r^2/angular j * ∫ n : Angle, ∑ i : Axis, seedSphereMixedFluxAt D v (u,r) i n.val *
        sphereGradient (H.atMode j) n.val i ∂solid) r := by
  exact seedSphere_mixedFluxRead_hasDerivAt D j v (fun i n => sphereGradient (H.atMode j) n i)
    hr ha hk hK (fun n i =>
      (sphereGradient_component_smooth (H.smooth j.degree j.component 4) i
        (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero))).of_le
          (by decide)) hm

/-- The longitudinal shift momentum derivative on the marked cut. -/
theorem seedSphere_mixedFlux_hasDerivAt (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) {r : ℝ} (hr : r ≠ 0) (ha : angular j ≠ 0) (hk : D.k (0,r) ≠ 0)
    (hK : DifferentiableAt ℝ (fun s => D.k (0,s)) r)
    (hm : ∀ᶠ s in 𝓝 r, ∀ n : Angle, ∀ i, ContDiffAt ℝ 2 (seedSphereShift D v i) ((0,s),n.val)) :
    HasDerivAt (fun s => s^4*deriv (seedProjectedShift D H j v) s / D.k (0,s))
      (r^2/angular j * ∫ n : Angle, ∑ i : Axis, seedSphereMixedFlux D v r i n.val *
        sphereGradient (H.atMode j) n.val i ∂solid) r := by
  rw [show seedProjectedShift D H j v = _ from funext (seedProjectedShift_eq D H j v)]
  exact seedSphere_mixedFlux_hasDerivAt_at D H j v hr ha hk hK hm

theorem seedSphere_readScalar_hasDerivAt_at (H : Harmonics) (j : ModeIndex)
    {F : QuotientPoint × Space3 → ℝ} {u r : ℝ}
    (hF : ∀ n : Angle, ContDiffAt ℝ 1 F ((u,r),n.val)) :
    HasDerivAt (fun s => readScalar H j (fun n => F ((u,s),n)))
      (readScalar H j (fun n => flatRicciCutDerivative F ((u,r),n))) r := by
  let Y := H.atMode j
  have hy (n : Space3) : ContDiffAt ℝ 1 Y n := (H.smooth j.degree j.component 1).contDiffAt
  refine (flatRicciCut_integral_hasDerivAt (F := fun p => F p * Y p.2) (fun n =>
     (hF n).mul ((hy n.val).comp (((u,r),n.val) : QuotientPoint × Space3) contDiffAt_snd))).congr_deriv ?_
  exact integral_congr_ae (.of_forall fun n => by
    change flatRicciCutDerivative (fun p => F p*Y p.2) ((u,r),n.val) =
      flatRicciCutDerivative F ((u,r),n.val)*Y n.val
    exact flatRicci_cutDerivative_angularProduct (hF n).differentiableAt_one (hy n.val).differentiableAt_one)

theorem seedSphere_readScalar_hasDerivAt (H : Harmonics) (j : ModeIndex)
    {F : QuotientPoint × Space3 → ℝ} {r : ℝ}
    (hF : ∀ n : Angle, ContDiffAt ℝ 1 F ((0,r),n.val)) :
    HasDerivAt (fun s => readScalar H j (fun n => F ((0,s),n)))
      (readScalar H j (fun n => flatRicciCutDerivative F ((0,r),n))) r :=
  seedSphere_readScalar_hasDerivAt_at H j hF

theorem seedSphere_blockRead_hasDerivAt (D : Diamond e b z) (v : Metric4)
    (T : Space3 → Mat3) {u r : ℝ}
    (hT : ∀ (n : Angle) (i l : Axis), ContDiffAt ℝ 1 (fun w => T w i l) n.val)
    (hB : ∀ n : Angle, ∀ i l : Axis, ContDiffAt ℝ 1
      (fun p => seedSphereBlock D v p i l) ((u,r),n.val)) :
    HasDerivAt (fun s => ∫ n : Angle, dot3 (seedSphereBlock D v ((u,s),n.val)) (T n.val) ∂solid)
      (∫ n : Angle, dot3 (seedSphereBlockJet D v ((u,r),n.val)) (T n.val) ∂solid) r := by
  let F (p : QuotientPoint × Space3) := dot3 (seedSphereBlock D v p) (T p.2)
  have hF (n : Angle) : ContDiffAt ℝ 1 F ((u,r),n.val) := by
    unfold F dot3
    exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun l _ =>
      (hB n i l).mul ((hT n i l).comp ((u,r),n.val) contDiffAt_snd)
  refine (flatRicciCut_integral_hasDerivAt hF).congr_deriv ?_
  exact integral_congr_ae (.of_forall fun n => by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
      (flatRicci_cutDerivative_hasDerivAt (hB n i l).differentiableAt_one).mul_const (T n.val i l)
    exact (flatRicci_cutDerivative_hasDerivAt (hF n).differentiableAt_one).unique h)

theorem seedSphere_evenBlockRead_hasDerivAt (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Metric4) {u r : ℝ}
    (hB : ∀ n : Angle, ∀ i l : Axis, ContDiffAt ℝ 1
      (fun p => seedSphereBlock D v p i l) ((u,r),n.val)) :
    HasDerivAt (fun s => ∫ n : Angle, dot3 (seedSphereBlock D v ((u,s),n.val))
      (sphereHess (H.atMode j) n.val) ∂solid)
      (∫ n : Angle, dot3 (seedSphereBlockJet D v ((u,r),n.val))
        (sphereHess (H.atMode j) n.val) ∂solid) r :=
  seedSphere_blockRead_hasDerivAt D v (sphereHess (H.atMode j))
    (fun n i l => facePolar_sphereHessContDiffAt H j
      (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp n.property).trans_ne one_ne_zero)) i l) hB

/-- The differentiated block read uses the ordinary derivative of X/r on
an open neighborhood of the positive cut. -/
theorem seedSphere_blockJet_hasDerivAt (D : Diamond e b z) (H : Harmonics) (j : ModeIndex) (v : Source)
    {r : ℝ} (hr : r ≠ 0)
    (hB : ∀ n : Angle, ∀ i l : Axis, ContDiffAt ℝ 1
      (fun p => seedSphereBlock D v.1 p i l) ((0,r),n.val)) :
    HasDerivAt (fun s => c.gamma*polarA c (angular j)*(rawEven D H v j s 0/s))
      (∫ n : Angle, dot3 (seedSphereBlockJet D v.1 ((0,r),n.val))
        (sphereHess (H.atMode j) n.val) ∂solid) r := by
  refine (seedSphere_evenBlockRead_hasDerivAt D H j v.1 hB).congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hr] with s hs
  exact (seedSphere_block_read D H j v hs).symm

/-- The raw shape divided by radius is differentiable at a positive cut.
When the harmonic normalization vanishes, the raw component is identically zero. -/
theorem seedSphere_rawShape_differentiableAt (D : Diamond e b z) (H : Harmonics) (j : ModeIndex) (v : Source)
    {r : ℝ} (hr : r ≠ 0)
    (hB : ∀ n : Angle, ∀ i l : Axis, ContDiffAt ℝ 1
      (fun p => seedSphereBlock D v.1 p i l) ((0,r),n.val)) :
    DifferentiableAt ℝ (fun s => rawEven D H v j s 0/s) r := by
  let A := polarA c (angular j)
  by_cases hA : A = 0
  · have he : (fun s => rawEven D H v j s 0/s) = fun _ => 0 := by
      funext s
      change A*s*_/s = 0
      rw [hA,zero_mul,zero_mul,zero_div]
    rw [he]
    exact differentiableAt_const 0
  · have hc : c.gamma*A ≠ 0 := mul_ne_zero (QG.Geometry.gamma_pos c).ne' hA
    have hd := (seedSphere_blockJet_hasDerivAt D H j v hr hB).differentiableAt.const_mul (c.gamma*A)⁻¹
    apply hd.congr_of_eventuallyEq
    exact .of_forall fun s => by
      change rawEven D H v j s 0/s = (c.gamma*A)⁻¹ * ((c.gamma*A)*(rawEven D H v j s 0/s))
      rw [← mul_assoc,inv_mul_cancel₀ hc,one_mul]

/-- Conversion between the manuscript's shear coefficient and the raw shape
read. The derivative formula is valid at the dipole without dividing by A. -/
theorem seedSphere_shape_coefficients (D : Diamond e b z) (H : Harmonics) (j : ModeIndex)
    (v : Source) (r : ℝ) :
    let a := angular j
    let A := polarA c a
    a*(a-2)*seedProjectedShear D H j v r = c.gamma*A*(rawEven D H v j r 0/r) ∧
      (0 < a → (a-2)*deriv (seedProjectedShear D H j v) r =
        (c.gamma*A/a)*deriv (fun s => rawEven D H v j s 0/s) r) := by
  intro a A
  have hγ := QG.Geometry.gamma_pos c
  have hpos : 0 ≤ a*(a-2) := by
    by_cases hj : 2 ≤ j.degree
    · have h : (2 : ℝ) ≤ j.degree := by exact_mod_cast hj
      have ha : 6 ≤ a := by
        dsimp [a,angular]
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (j.degree : ℝ)+3 by positivity)]
      exact mul_nonneg (by linarith) (by linarith)
    · have h : j.degree = 0 ∨ j.degree = 1 := by omega
      rcases h with h | h <;> norm_num [a,angular,h]
  have hAA : c.gamma*A^2 = a*(a-2) := by
    have h : A^2 = a*(a-2)/c.gamma := Real.sq_sqrt (div_nonneg hpos hγ.le)
    rw [h]
    field_simp [hγ.ne']
  have he : seedProjectedShear D H j v = fun s => A⁻¹*(rawEven D H v j s 0/s) := by
    funext s
    change rawEven D H v j s 0/(A*s) = _
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  rw [he]
  by_cases hA : A = 0
  · simp [hA]
  have hc : a*(a-2)*A⁻¹ = c.gamma*A := by
    rw [← hAA]
    field_simp [hA]
  constructor
  · exact (mul_assoc _ _ _).symm.trans (congrArg (· * (rawEven D H v j r 0/r)) hc)
  · intro ha
    rw [deriv_const_mul_field,← mul_assoc]
    have hd : (a-2)*A⁻¹ = c.gamma*A/a := by
      apply (eq_div_iff ha.ne').mpr
      linear_combination hc
    rw [hd]

end QG.Scalar.Laboratory
