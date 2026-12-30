import QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation
import QG.Scalar.Measurements.Area.Focusing.AngularGreen

/-! Integration by parts for the odd angular pairing. -/

noncomputable section
open Filter MeasureTheory Matrix Set QG.ScalarModel QG.ScalarModel.Null QG.Geometry
open scoped ContDiff InnerProductSpace Matrix Topology

namespace QG.Scalar.Laboratory

open private rotationDeriv rotationDeriv_smooth rotationDeriv_adjoint solid_continuous_integrable
  from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private crossMatrix_mul_Project from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleCanonical
open private freeVariationTensor from QG.Scalar.Measurements.Area.Multipoles.OddQuadrupoleScreenVariation

private theorem axis_decomposition (v : Space3) : (∑ i, v i • axis i) = v := by
  ext j
  change (∑ i, v i • axis i) j = v j
  simp [axis, WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply, mul_ite]

private theorem oddCurl_fderiv_eq_rotations (Y f : Function3) (x : Space3) :
    fderiv ℝ f x (oddCurl Y x) =
      partialD Y 0 x * rotationDeriv 1 2 f x -
        partialD Y 1 x * rotationDeriv 0 2 f x +
        partialD Y 2 x * rotationDeriv 0 1 f x := by
  let X := oddCurl Y x
  have he : X.ofLp = (-crossMatrix x) *ᵥ (fun a => partialD Y a x) := by
    change (-crossMatrix x) *ᵥ (Project x *ᵥ (fun a => partialD Y a x)) = _
    rw [Matrix.mulVec_mulVec, neg_mul, crossMatrix_mul_Project]
  change fderiv ℝ f x X = _
  conv_lhs => rw [← axis_decomposition X]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, show ∀ i, fderiv ℝ f x (axis i) = partialD f i x from fun _ => rfl]
  simp [he, Matrix.mulVec, dotProduct, Fin.sum_univ_three, crossMatrix, rotationDeriv]
  ring

/-- The odd one-form integrates to zero against an angular gradient,
with the same solid-angle measure as the canonical readings. -/
theorem oddCurl_gradient_solid_integral {Y f : Function3} (hY : ContDiff ℝ 2 Y)
    (hf : ContDiff ℝ 1 f) :
    (∫ n : Angle, fderiv ℝ f n.val (oddCurl Y n.val) ∂solid) = 0 := by
  have hPart (i : Axis) : ContDiff ℝ 1 (partialD Y i) := partialD_smooth hY i
  have hI (i j k : Axis) :
      Integrable (fun n : Angle => partialD Y i n.val * rotationDeriv j k f n.val) solid :=
    solid_continuous_integrable ((hPart i).continuous.mul (rotationDeriv_smooth hf j k).continuous)
  have hJ (i j k : Axis) :
      Integrable (fun n : Angle => rotationDeriv j k (partialD Y i) n.val * f n.val) solid :=
    solid_continuous_integrable ((rotationDeriv_smooth (hPart i) j k).continuous.mul hf.continuous)
  simp_rw [oddCurl_fderiv_eq_rotations]
  have hI₀ : Integrable (fun n : Angle =>
      partialD Y 0 n.val * rotationDeriv 1 2 f n.val -
        partialD Y 1 n.val * rotationDeriv 0 2 f n.val) solid := (hI 0 1 2).sub (hI 1 0 2)
  have hJ₀ : Integrable (fun n : Angle =>
      rotationDeriv 1 2 (partialD Y 0) n.val * f n.val -
        rotationDeriv 0 2 (partialD Y 1) n.val * f n.val) solid := (hJ 0 1 2).sub (hJ 1 0 2)
  rw [integral_add hI₀ (hI 2 0 1), integral_sub (hI 0 1 2) (hI 1 0 2),
    rotationDeriv_adjoint (hPart 0) hf 1 2, rotationDeriv_adjoint (hPart 1) hf 0 2,
    rotationDeriv_adjoint (hPart 2) hf 0 1]
  have hCombine :
      -(∫ n : Angle, rotationDeriv 1 2 (partialD Y 0) n.val * f n.val ∂solid) -
        -(∫ n : Angle, rotationDeriv 0 2 (partialD Y 1) n.val * f n.val ∂solid) +
        -(∫ n : Angle, rotationDeriv 0 1 (partialD Y 2) n.val * f n.val ∂solid) =
      -(∫ n : Angle, rotationDeriv 1 2 (partialD Y 0) n.val * f n.val -
        rotationDeriv 0 2 (partialD Y 1) n.val * f n.val +
        rotationDeriv 0 1 (partialD Y 2) n.val * f n.val ∂solid) := by
    rw [integral_add hJ₀ (hJ 2 0 1), integral_sub (hJ 0 1 2) (hJ 1 0 2)]
    ring
  rw [hCombine]
  have he (n : Angle) :
      rotationDeriv 1 2 (partialD Y 0) n.val * f n.val -
        rotationDeriv 0 2 (partialD Y 1) n.val * f n.val +
        rotationDeriv 0 1 (partialD Y 2) n.val * f n.val = 0 := by
    unfold rotationDeriv
    rw [congrFun (partialD_comm hY 0 2) n.val, congrFun (partialD_comm hY 0 1) n.val,
      congrFun (partialD_comm hY 1 2) n.val]
    ring
  simp only [he, integral_zero, neg_zero]

/-- The same angular integration by parts when the scalar only has smooth
data away from the origin, as for matched angular ray displacements. -/
theorem oddCurl_gradient_solid_integral_of_punctured {Y f : Function3} (hY : ContDiff ℝ 2 Y)
    (hf : ∀ x : Space3, x ≠ 0 → ContDiffAt ℝ 1 f x) :
    (∫ n : Angle, fderiv ℝ f n.val (oddCurl Y n.val) ∂solid) = 0 := by
  let q (x : Space3) := 4 * ‖x‖ ^ 2 - 1
  let χ (x : Space3) := Real.smoothTransition (q x)
  let F (x : Space3) := χ x * f x
  have hq : ContDiff ℝ 1 q :=
    ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)
  have hχ : ContDiff ℝ 1 χ := Real.smoothTransition.contDiff.comp hq
  have hF : ContDiff ℝ 1 F := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x = 0
    · subst x
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have hneg : ∀ᶠ x in 𝓝 (0 : Space3), q x < 0 :=
        hq.continuous.continuousAt.eventually_lt continuousAt_const (by norm_num [q])
      exact hneg.mono fun x hx => by simp [F,χ,Real.smoothTransition.zero_of_nonpos hx.le]
    · exact hχ.contDiffAt.mul (hf x hx)
  have he (n : Angle) : F =ᶠ[𝓝 n.val] f := by
    have hpos : ∀ᶠ x in 𝓝 n.val, 1 < q x :=
      continuousAt_const.eventually_lt hq.continuous.continuousAt
        (by norm_num [q,mem_sphere_zero_iff_norm.mp n.property])
    exact hpos.mono fun x hx => by simp [F,χ,Real.smoothTransition.one_of_one_le hx.le]
  have hi : (∫ n : Angle, fderiv ℝ f n.val (oddCurl Y n.val) ∂solid) =
      ∫ n : Angle, fderiv ℝ F n.val (oddCurl Y n.val) ∂solid := by
    apply integral_congr_ae
    exact ae_of_all _ fun n => congrArg (fun L : Space3 →L[ℝ] ℝ => L (oddCurl Y n.val))
      (he n).fderiv_eq.symm
  exact hi.trans (oddCurl_gradient_solid_integral hY hF)

/-- The averaged mixed identity. The term removed by odd angular
integration by parts is precisely the gradient of the sum of the
time displacement and the radial displacement. -/
theorem oddQuadrupole_mixed_solid_integral {c : Constants} {I : Band} {z : Amp}
    (hz : Annular z) {U : ℝ → Rays} (hU : Canonical.FlatCone.RaysAt c I z U)
    (H : Harmonics) (j : Fin 5) {r : ℝ} (hr : 0 < r) :
    let Y := H.atMode (oddQuadrupoleMode j)
    let J (m : Space3) (t : ℝ) := deriv (fun a => U a m t) 0
    (∫ n : Angle,
      let X := oddCurl Y n.val
      metricPair (freeVariationTensor c z (2 * I.center - r, r • n.val)) (-1,n.val)
        (r • ((0,X) : ScalarModel.Four)) +
        minkowski (deriv (J n.val) r) (r • ((0,X) : ScalarModel.Four)) -
        ⟪X,(J n.val r).2⟫_ℝ ∂solid) = 0 := by
  let Y := H.atMode (oddQuadrupoleMode j)
  let J (m : Space3) (t : ℝ) := deriv (fun a => U a m t) 0
  let F (m : Space3) := (J m r).1 + ⟪m,(J m r).2⟫_ℝ
  have hF (m : Space3) (hm : m ≠ 0) : ContDiffAt ℝ 1 F m := by
    have hJ := matchedSky_displacement_contDiffAt hU (norm_pos_iff.mpr hm) hr
    exact hJ.fst.add (ContDiffAt.inner ℝ contDiffAt_id hJ.snd)
  have hY : ContDiff ℝ 2 Y := H.smooth 2 j 2
  have h := oddCurl_gradient_solid_integral_of_punctured (f := F) hY hF
  have he (n : Angle) :
      let X := oddCurl Y n.val
      metricPair (freeVariationTensor c z (2 * I.center - r, r • n.val)) (-1,n.val)
        (r • ((0,X) : ScalarModel.Four)) +
        minkowski (deriv (J n.val) r) (r • ((0,X) : ScalarModel.Four)) -
        ⟪X,(J n.val r).2⟫_ℝ = -fderiv ℝ F n.val X := by
    have hn : 0 < ‖n.val‖ := by rw [mem_sphere_zero_iff_norm.mp n.property]; norm_num
    have hMixed := oddQuadrupole_positionVariation_mixed hz hU H j n hr
    dsimp only at hMixed
    rw [matchedSky_angularDisplacement_gradient hU hn hr] at hMixed
    dsimp only [F,J,Y]
    linear_combination hMixed
  dsimp only
  rw [integral_congr_ae (ae_of_all _ he), integral_neg, h, neg_zero]


end QG.Scalar.Laboratory
