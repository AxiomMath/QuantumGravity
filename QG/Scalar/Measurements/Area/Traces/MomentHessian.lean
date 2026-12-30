import QG.Scalar.Measurements.Area.Traces.MomentExtension
import QG.Scalar.Measurements.Area.Traces.OpticalDivergence
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The two transverse derivatives of the ambient zonal moments. -/

noncomputable section
open Filter Matrix MeasureTheory Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Geometry QG.Scalar.Barriers
open scoped ContDiff Matrix InnerProductSpace Topology

namespace QG.Scalar.Measurements.Area.Cone

open private solid_continuous_integrable coordinate_partial coordinate_smooth
  from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private ambientZonalMoment ambientZonalMoment_eq_radial momentRadialFactor
  momentRadialFactor_at_one zonalMomentFactor from QG.Scalar.Measurements.Area.Traces.MomentExtension
open private dot3_sphereHess_of_screen from QG.Scalar.Measurements.Area.Traces.TensorMoments
open private opticalWeight opticalAffine opticalQuadratic opticalTensor opticalColumn_eq_project_map
  optical_symm_sum optical_sum_transverse from QG.Scalar.Measurements.Area.Traces.OpticalDivergence
open private project_transpose from QG.Scalar.BlackHoles.Barriers.RadialWaves.TensorAlgebra

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance

private theorem partialD_solid_integral {F : Space3 → Angle → ℝ}
    {D : Space3 → Angle → Space3 →L[ℝ] ℝ}
    (hF : Continuous (Function.uncurry F)) (hD : Continuous (Function.uncurry D))
    (hFD : ∀ x n, HasFDerivAt (fun y => F y n) (D x n) x) (x : Space3) (i : Axis) :
    partialD (fun y => ∫ n : Angle, F y n ∂solid) i x = ∫ n : Angle, D x n (axis i) ∂solid := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x 1).prod isCompact_univ).bddAbove_image hD.norm.continuousOn
  have hCont (y : Space3) : Continuous (F y) := hF.comp (continuous_const.prodMk continuous_id)
  have hDCont : Continuous (D x) := hD.comp (continuous_const.prodMk continuous_id)
  have hInt : Integrable (D x) solid :=
    hDCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := solid) (F := F) (F' := D)
    (bound := fun _ => M) (ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => (hCont y).aestronglyMeasurable)
    ((hCont x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hDCont.aestronglyMeasurable
    (ae_of_all _ fun n y hy => hM ⟨(y,n),⟨ball_subset_closedBall hy,mem_univ n⟩,rfl⟩)
    (integrable_const M) (ae_of_all _ fun n y _ => hFD y n)
  rw [partialD, h.fderiv, ContinuousLinearMap.integral_apply hInt]

private def zonalDerivative (n : Angle) : Space3 →L[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • innerSL ℝ n.val

private theorem zonalDerivative_continuous : Continuous zonalDerivative := by
  unfold zonalDerivative
  have hc : Continuous (fun _ : Angle => (2 : ℝ)⁻¹) := continuous_const
  exact hc.smul ((innerSL ℝ : Space3 →L[ℝ] Space3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val)

private theorem zonalDerivative_axis (n : Angle) (i : Axis) :
    zonalDerivative n (axis i) = n.val i / 2 := by
  simp [zonalDerivative, axis, EuclideanSpace.inner_single_right, div_eq_inv_mul]

private theorem zonalCoordinate_momentum_hasFDeriv (n : Angle) (x : Space3) :
    HasFDerivAt (fun y => zonalCoordinate y n.val) (zonalDerivative n) x := by
  unfold zonalCoordinate zonalDerivative
  have h := (((innerSL ℝ n.val).hasFDerivAt (x := x)).const_add 1).mul_const (2 : ℝ)⁻¹
  convert h using 1
  funext y
  change (1+⟪y,n.val⟫_ℝ)/2 = (1+⟪n.val,y⟫_ℝ)*2⁻¹
  rw [real_inner_comm y n.val, div_eq_mul_inv]

private theorem partialD_zonalMoment_succ {b : Angle → ℝ} (hb : Continuous b) (m : ℕ)
    (x : Space3) (i : Axis) :
    partialD (fun y => ∫ n : Angle, b n * zonalCoordinate y n.val^(m+1) ∂solid) i x =
      (m+1 : ℝ) * (∫ n : Angle, (b n * (n.val i / 2)) * zonalCoordinate x n.val^m ∂solid) := by
  let F (x : Space3) (n : Angle) := b n * zonalCoordinate x n.val^(m+1)
  let D (x : Space3) (n : Angle) : Space3 →L[ℝ] ℝ :=
    (b n * ((m+1 : ℝ) * zonalCoordinate x n.val^m)) • zonalDerivative n
  have hz : Continuous (fun q : Space3 × Angle => zonalCoordinate q.1 q.2.val) := by
    unfold zonalCoordinate
    fun_prop
  have hFD (y : Space3) (n : Angle) : HasFDerivAt (fun x => F x n) (D y n) y := by
    dsimp only [D]
    rw [mul_smul]
    simpa only [F, Nat.cast_succ, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
      (((zonalCoordinate_momentum_hasFDeriv n y).pow (m+1)).const_mul (b n))
  change partialD (fun y => ∫ n : Angle, F y n ∂solid) i x = _
  rw [partialD_solid_integral (F := F) (D := D) ((hb.comp continuous_snd).mul (hz.pow (m+1)))
    (((hb.comp continuous_snd).mul ((hz.pow m).const_mul (m+1 : ℝ))).smul
      (zonalDerivative_continuous.comp continuous_snd)) hFD, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun n => by
    simp only [D, _root_.smul_apply, smul_eq_mul, zonalDerivative_axis]
    ring)

private theorem ambientZonalMoment_partial₂ (l : ℕ) (i : Fin (2*l+1)) (m : ℕ)
    (x : Space3) (a b : Axis) :
    cartesianHessian (ambientZonalMoment l i (m+2)) x a b =
      (((m : ℝ)+2)*((m : ℝ)+1)/4) *
        ∫ n : Angle, (modes.Y l i n.val * (n.val a*n.val b)) * zonalCoordinate x n.val^m ∂solid := by
  let y (n : Angle) := modes.Y l i n.val
  have hy : Continuous y := (modes.smooth l i 0).continuous.comp continuous_subtype_val
  have hna : Continuous (fun n : Angle => n.val a/2) :=
    ((coordinate_smooth a 0).continuous.comp continuous_subtype_val).div_const _
  change partialD (partialD (ambientZonalMoment l i (m+1+1)) a) b x = _
  rw [show partialD (ambientZonalMoment l i (m+1+1)) a = _ from
    funext fun z => partialD_zonalMoment_succ hy (m+1) z a, partialD_scale]
  dsimp only
  rw [partialD_zonalMoment_succ (b := fun n => y n * (n.val a/2)) (hy.mul hna) m x b]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun n => by dsimp [y]; push_cast; ring)

private theorem partialD_congr_germ {f g : Function3} {x : Space3}
    (h : f =ᶠ[𝓝 x] g) (i : Axis) : partialD f i =ᶠ[𝓝 x] partialD g i := by
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  have hy' : f =ᶠ[𝓝 y] g := hy
  rw [partialD, partialD, hy'.fderiv_eq (𝕜 := ℝ)]

private theorem radialSquared_contDiff : ContDiff ℝ 2 (fun x : Space3 => ‖x‖^2) :=
  contDiff_norm_sq ℝ

private theorem radialSquared_partial (x : Space3) (a : Axis) :
    partialD (fun y : Space3 => ‖y‖^2) a x = 2*x a := by
  rw [partialD, fderiv_norm_sq_apply]
  simp [axis, EuclideanSpace.inner_single_right]

private theorem partialD_radialSquared_comp {g : ℝ → ℝ} {x : Space3}
    (hg : DifferentiableAt ℝ g (‖x‖^2)) (a : Axis) :
    partialD (fun y : Space3 => g (‖y‖^2)) a x = deriv g (‖x‖^2) * (2*x a) := by
  have h := hg.hasDerivAt.comp_hasFDerivAt x
    ((radialSquared_contDiff.differentiable (by norm_num) x).hasFDerivAt)
  change HasFDerivAt (fun y => g (‖y‖^2)) _ x at h
  rw [partialD, h.fderiv]
  change deriv g (‖x‖^2) * partialD (fun y : Space3 => ‖y‖^2) a x = _
  rw [radialSquared_partial]

private theorem momentSquaredFactor_smooth (l m : ℕ) (t : ℝ) (ht : 0 < t) :
    ContDiffAt ℝ 2 (fun s : ℝ => momentRadialFactor l m (Real.sqrt s)) t := by
  have hs : ContDiffAt ℝ 2 Real.sqrt t := Real.contDiffAt_sqrt (ne_of_gt ht)
  unfold momentRadialFactor
  exact ((hs.inv (Real.sqrt_pos.2 ht).ne').pow l).mul
    (ContDiffAt.sum fun k _ => (((hs.pow k).mul (((contDiffAt_const.sub hs).div_const 2).pow _)).mul
      contDiffAt_const).mul contDiffAt_const)

private theorem radialProduct_hessian {g : ℝ → ℝ} {Y : Function3} (hY : ContDiff ℝ 2 Y)
    {e : Space3} (hg : ContDiffAt ℝ 2 g (‖e‖^2)) (a b : Axis) :
    cartesianHessian (fun x => g (‖x‖^2) * Y x) e a b =
      g (‖e‖^2) * cartesianHessian Y e a b +
      (2 * deriv g (‖e‖^2)) * (e b * partialD Y a e + e a * partialD Y b e) +
      Y e * (4 * deriv (deriv g) (‖e‖^2) * (e a*e b) +
        (2 * deriv g (‖e‖^2)) * (if a = b then 1 else 0)) := by
  let R (x : Space3) := g (‖x‖^2)
  let D (x : Space3) := deriv g (‖x‖^2)
  let Dh (x : Space3) := deriv (deriv g) (‖x‖^2)
  let L (i : Axis) (x : Space3) := 2*x i
  have hL (i : Axis) : DifferentiableAt ℝ (L i) e :=
    ((coordinate_smooth i 1).differentiable one_ne_zero e).const_mul _
  have hYs (x : Space3) : DifferentiableAt ℝ Y x := hY.differentiable (by norm_num) x
  have hYa : DifferentiableAt ℝ (partialD Y a) e :=
    (partialD_smooth (m := 1) hY a).differentiable one_ne_zero e
  have hNorm (x : Space3) : DifferentiableAt ℝ (fun y : Space3 => ‖y‖^2) x :=
    radialSquared_contDiff.differentiable (by norm_num) x
  have hG : DifferentiableAt ℝ g (‖e‖^2) := hg.differentiableAt (by norm_num)
  have hG' : DifferentiableAt ℝ (deriv g) (‖e‖^2) :=
    (hg.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hR : DifferentiableAt ℝ R e := hG.comp e (hNorm e)
  have hD : DifferentiableAt ℝ D e := by
    change DifferentiableAt ℝ (deriv g ∘ fun y : Space3 => ‖y‖^2) e
    exact hG'.comp e (hNorm e)
  have hNearby : ∀ᶠ x in 𝓝 e, ContDiffAt ℝ 2 g (‖x‖^2) :=
    radialSquared_contDiff.continuous.continuousAt.eventually (hg.eventually (by decide))
  have hE : partialD (fun x => R x * Y x) a =ᶠ[𝓝 e]
      fun x => R x * partialD Y a x + Y x * (D x * L a x) := by
    filter_upwards [hNearby] with x hx
    have hX : DifferentiableAt ℝ g (‖x‖^2) := hx.differentiableAt (by norm_num)
    have hRx : DifferentiableAt ℝ R x := hX.comp x (hNorm x)
    rw [partialD_mul hRx (hYs x) a]
    exact congrArg (fun q => R x * partialD Y a x + Y x * q)
      (partialD_radialSquared_comp hX a)
  have hL' : partialD (L a) b e = 2*(if a = b then 1 else 0) := by
    unfold L
    rw [partialD_scale]
    dsimp only
    rw [coordinate_partial]
  have hR' : partialD R b e = D e * L b e := partialD_radialSquared_comp hG b
  have hD' : partialD D b e = Dh e * L b e := partialD_radialSquared_comp hG' b
  have hPair :
      partialD (fun x => R x * partialD Y a x + Y x * (D x * L a x)) b e =
        partialD (fun x => R x * partialD Y a x) b e +
        partialD (fun x => Y x * (D x * L a x)) b e := by
    unfold partialD
    rw [fderiv_fun_add (f := fun y => R y * (fderiv ℝ Y y) (axis a))
      (g := fun y => Y y * (D y * L a y)) (hR.mul hYa) ((hYs e).mul (hD.mul (hL a)))]
    rfl
  change partialD (partialD (fun x => R x * Y x) a) b e = _
  rw [(partialD_congr_germ hE b).eq_of_nhds, hPair, partialD_mul hR hYa,
    partialD_mul (g := fun y => D y * L a y) (hYs e) (hD.mul (hL a)),
    partialD_mul hD (hL a), hL', hD', hR']
  change R e * partialD (partialD Y a) b e + partialD Y a e * (D e * L b e) +
    (Y e * (D e*(2*(if a = b then 1 else 0))+L a e*(Dh e*L b e)) +
      D e*L a e*partialD Y b e) = _
  simp only [cartesianHessian, Matrix.of_apply, R, D, L, Dh]
  ring

private theorem dot3_hessian_radialProduct {g : ℝ → ℝ} {Y : Function3} (hY : ContDiff ℝ 2 Y)
    {e : Space3} (hg : ContDiffAt ℝ 2 g (‖e‖^2))
    {Z : Mat3} (hS : Zᵀ = Z) (hTr : Z.trace = 0) (hZ : e.ofLp ᵥ* Z = 0) :
    dot3 Z (cartesianHessian (fun x => g (‖x‖^2)*Y x) e) =
      g (‖e‖^2) * dot3 Z (cartesianHessian Y e) := by
  let c := 2*deriv g (‖e‖^2)
  let d := 4*deriv (deriv g) (‖e‖^2)
  have hDiag : (∑ a : Axis, ∑ b : Axis, Z a b*(if a = b then 1 else 0)) = 0 := by
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact hTr
  have hTrans (f : Axis → ℝ) : (∑ a : Axis, ∑ b : Axis, Z a b*(e b*f a)) = 0 :=
    (optical_symm_sum hS fun a b => e a*f b).trans (optical_sum_transverse hZ f)
  have hExpand (a b : Axis) :
      Z a b * (g (‖e‖^2)*cartesianHessian Y e a b +
        c*(e b*partialD Y a e+e a*partialD Y b e) +
        Y e*(d*(e a*e b)+c*(if a = b then 1 else 0))) =
      g (‖e‖^2)*(Z a b*cartesianHessian Y e a b) +
        c*(Z a b*(e b*partialD Y a e)) + c*(Z a b*(e a*partialD Y b e)) +
        (Y e*d)*(Z a b*(e a*e b)) + (Y e*c)*(Z a b*(if a = b then 1 else 0)) := by ring
  unfold dot3
  simp only [radialProduct_hessian hY hg]
  change (∑ a : Axis, ∑ b : Axis, Z a b *
    (g (‖e‖^2)*cartesianHessian Y e a b +
        c*(e b*partialD Y a e+e a*partialD Y b e) +
        Y e*(d*(e a*e b)+c*(if a = b then 1 else 0)))) = _
  simp only [hExpand, Finset.sum_add_distrib, ← Finset.mul_sum, hTrans,
    optical_sum_transverse hZ, hDiag, mul_zero, add_zero]

private theorem ambientZonalMoment_contract_radial (e : Angle) (l : ℕ) (i : Fin (2*l+1)) (m : ℕ)
    {Z : Mat3} (hS : Zᵀ = Z) (hTr : Z.trace = 0) (hZ : e.val.ofLp ᵥ* Z = 0) :
    dot3 Z (cartesianHessian (ambientZonalMoment l i m) e.val) =
      zonalMomentFactor l m * dot3 Z (sphereHess (modes.Y l i) e.val) := by
  let g (s : ℝ) := momentRadialFactor l m (Real.sqrt s)
  have he : ‖e.val‖ = 1 := mem_sphere_zero_iff_norm.mp e.property
  have he' : e.val ≠ 0 := by intro h; simp [h] at he
  have hg : ContDiffAt ℝ 2 g (‖e.val‖^2) :=
    momentSquaredFactor_smooth l m _ (by positivity)
  have hGerm : ambientZonalMoment l i m =ᶠ[𝓝 e.val] fun x => g (‖x‖^2)*modes.Y l i x := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (show e.val ∈ ({0} : Set Space3)ᶜ from he')] with x hx
    simp only [g, Real.sqrt_sq (norm_nonneg _)]
    exact ambientZonalMoment_eq_radial l i m hx
  have hEq :
      cartesianHessian (ambientZonalMoment l i m) e.val =
        cartesianHessian (fun x => g (‖x‖^2)*modes.Y l i x) e.val := by
    ext a b
    exact ((partialD_congr_germ (partialD_congr_germ hGerm a) b).eq_of_nhds)
  rw [hEq, dot3_hessian_radialProduct (modes.smooth l i 2) hg hS hTr hZ,
    dot3_sphereHess_of_screen _ he hS hTr hZ]
  rw [show g (‖e.val‖^2) = momentRadialFactor l m 1 by
    dsimp only [g]; rw [Real.sqrt_sq (norm_nonneg _), he], momentRadialFactor_at_one]

private theorem ambientZonalMoment_contract_integral (e : Angle) (l : ℕ)
    (i : Fin (2*l+1)) (m : ℕ) (Z : Mat3) :
    dot3 Z (cartesianHessian (ambientZonalMoment l i (m+2)) e.val) =
      (((m : ℝ)+2)*((m : ℝ)+1)/4) *
        ∫ n : Angle, opticalWeight e.val m n.val * opticalQuadratic Z n.val * modes.Y l i n.val ∂solid := by
  let C := ((m : ℝ)+2)*((m : ℝ)+1)/4
  let F (a b : Axis) (n : Angle) : ℝ :=
    (modes.Y l i n.val * (n.val a*n.val b)) * zonalCoordinate e.val n.val^m
  have hI (a b : Axis) : Integrable (fun n : Angle => Z a b*F a b n) solid := by
    have hV : Continuous (zonalCoordinate e.val) := by unfold zonalCoordinate; fun_prop
    exact (solid_continuous_integrable ((((modes.smooth l i 0).continuous.mul
      ((coordinate_smooth a 0).continuous.mul (coordinate_smooth b 0).continuous)).mul
      (hV.pow m)))).const_mul _
  have hCoeff (a b : Axis) : Z a b * (C * ∫ n : Angle, F a b n ∂solid) =
      C * (∫ n : Angle, Z a b*F a b n ∂solid) := by rw [integral_const_mul]; ring
  simp only [dot3, ambientZonalMoment_partial₂]
  change (∑ a : Axis, ∑ b : Axis, Z a b * (C * ∫ n : Angle, F a b n ∂solid)) = _
  simp only [hCoeff, ← Finset.mul_sum]
  congr 1
  have hRow (a : Axis) :
      (∑ b : Axis, ∫ n : Angle, Z a b*F a b n ∂solid) =
        ∫ n : Angle, ∑ b : Axis, Z a b*F a b n ∂solid :=
    (integral_finsetSum _ (fun b _ => hI a b)).symm
  simp only [hRow]
  rw [← integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hI a b)]
  exact integral_congr_ae (ae_of_all _ fun n => by
    change (∑ a : Axis, ∑ b : Axis, Z a b*F a b n) = _
    simp only [F, opticalWeight, opticalAffine, opticalQuadratic, zonalCoordinate]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)

private theorem opticalTensor_contract_sphereHess {e n : Space3} (hn : ‖n‖ = 1)
    (l : ℕ) (i : Fin (2*l+1)) (m : ℕ) (Z : Mat3) :
    dot3 (opticalTensor e Z m n) (sphereHess (modes.Y l i) n) =
      opticalWeight e m n *
        dot3 (sphereHess (modes.Y l i) n)
          (QG.Scalar.Laboratory.opticalPlaneMap n e * Z * (QG.Scalar.Laboratory.opticalPlaneMap n e)ᵀ) := by
  let S := sphereHess (modes.Y l i) n
  let P := Project n
  let A := QG.Scalar.Laboratory.opticalPlaneMap n e
  have hP : Pᵀ = P := project_transpose n hn
  have hSP : Sᵀ * P = Sᵀ := by
    have h : P*S = S := project_mul_ttproject n hn _
    simpa only [transpose_mul,hP] using congrArg Matrix.transpose h
  have hPS : P*Sᵀ = Sᵀ := by
    have h : S*P = S := ttproject_mul_project n hn _
    simpa only [transpose_mul,hP] using congrArg Matrix.transpose h
  rw [QG.Scalar.Barriers.dot3_comm]
  unfold opticalTensor
  rw [opticalColumn_eq_project_map e n hn, transpose_mul, project_transpose n hn,
    dot3_eq_trace, Matrix.mul_smul, trace_smul, smul_eq_mul, dot3_eq_trace]
  change opticalWeight e m n * (Sᵀ * (P*A*Z*(Aᵀ*P))).trace = _
  congr 1
  calc
    _ = (Sᵀ * (A*Z*Aᵀ) * P).trace := by
      simp only [← Matrix.mul_assoc, hSP]
    _ = _ := by rw [trace_mul_comm, ← Matrix.mul_assoc, hPS]

/-- The monomial optical angular projection on a unit momentum screen.
The factor is the derivative of the full normalized zonal moment. -/
theorem polarOptical_zonalMoment (e : Angle) (l : ℕ) (i : Fin (2*l+1)) (m : ℕ)
    {Z : Mat3} (hS : Zᵀ = Z) (hTr : Z.trace = 0) (hZ : e.val.ofLp ᵥ* Z = 0) :
    (∫ n : Angle, zonalCoordinate e.val n.val^m *
      dot3 (sphereHess (modes.Y l i) n.val)
        (QG.Scalar.Laboratory.opticalPlaneMap n.val e.val * Z * (QG.Scalar.Laboratory.opticalPlaneMap n.val e.val)ᵀ) ∂solid) =
      (4*Real.pi * ((4*((m : ℝ)+4))/(((m : ℝ)+1)*((m : ℝ)+2))) * degreeMultiplier l (m+2)) *
        dot3 (sphereHess (modes.Y l i) e.val) Z := by
  have he := mem_sphere_zero_iff_norm.mp e.property
  have hC := ambientZonalMoment_contract_radial e l i (m+2) hS hTr hZ
  rw [ambientZonalMoment_contract_integral] at hC
  have hProj := opticalHessian_solid_moment (modes.smooth l i 2) he hS hTr hZ m
  have hPoint (n : Angle) :
      dot3 (opticalTensor e.val Z m n.val) (sphereHess (modes.Y l i) n.val) =
        opticalWeight e.val m n.val *
          dot3 (sphereHess (modes.Y l i) n.val)
            (QG.Scalar.Laboratory.opticalPlaneMap n.val e.val * Z * (QG.Scalar.Laboratory.opticalPlaneMap n.val e.val)ᵀ) :=
    opticalTensor_contract_sphereHess (mem_sphere_zero_iff_norm.mp n.property) l i m Z
  simp only [hPoint] at hProj
  change (∫ n : Angle, opticalWeight e.val m n.val *
    dot3 (sphereHess (modes.Y l i) n.val)
      (QG.Scalar.Laboratory.opticalPlaneMap n.val e.val * Z * (QG.Scalar.Laboratory.opticalPlaneMap n.val e.val)ᵀ) ∂solid) = _
  rw [hProj, QG.Scalar.Barriers.dot3_comm _ Z]
  simp only [zonalMomentFactor, Nat.cast_add, Nat.cast_ofNat] at hC
  have h1 : ((m : ℝ)+1) ≠ 0 := by positivity
  have h2 : ((m : ℝ)+2) ≠ 0 := by positivity
  have h3 : ((m : ℝ)+2+1) ≠ 0 := by positivity
  field_simp [h1,h2,h3] at hC ⊢
  linear_combination hC

end QG.Scalar.Measurements.Area.Cone
