import QG.Scalar.Measurements.NullFaces.Charts.FacePotentialTransport
import QG.Scalar.Measurements.NullFaces.Charts.FaceADMRawFlux
import QG.Scalar.Measurements.Area.Focusing.AngularGreen
import QG.Geometry.Constraints.FluxLimit
import QG.Scalar.Integration.Charts.CompensatedSpatialCurrent
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Endpoint charges of the coordinate Komar current on a regular punctured face. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields

namespace QG.Scalar.Laboratory

open private faceKomarDensity_affine_smooth faceVectorComponent_contDiffAt
  from QG.Scalar.Measurements.NullFaces.Charts.FaceCoordinateNoether
open private current_germ from QG.Scalar.Integration.Charts.CurrentCovariance
open private polar_ball from QG.Scalar.Measurements.Area.Focusing.AngularGreen
open private parameter_slice_derivative from QG.Scalar.Fields.Peierls.WaitParameterDerivative
open private FirstJet firstJet firstJet_sub jetBoundary jetBoundary_sub jetBoundary_differentiable
  lagrangeCurrent_eq_jetPair from QG.Scalar.Integration.Charts.CompensatedSpatialCurrent
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff)
open QG.Scalar.Integration (SmoothSpatialCurrentDirection)

set_option autoImplicit false

private theorem faceCut_smooth {c : Constants} {g : Metric4} {φ : Function4}
    {u : Source} {X : Four → Four} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) S)
    (hφ : ContDiffOn ℝ ∞ φ S) (hψ : ContDiffOn ℝ ∞ u.2 S)
    (hX : ContDiffOn ℝ ∞ X S) (hd : ∀ q ∈ S, (g q).det < 0)
    (a b : Index) : ContDiffOn ℝ 1 (faceKomarCutDensity c g φ u X a b) S := by
  have hΘ (i : Index) : ContDiffOn ℝ ∞ (einsteinScalarBoundaryFlux c g φ u i) S := by
    obtain ⟨O, _, hzero, hB⟩ := einsteinScalarBoundaryFlux_parameter_smooth
      (c := c) hS hg hd hφ hm hψ hm hψ i
    have hpath : ContDiffOn ℝ ∞ (fun q : Four => ((0 : ℝ), q)) S :=
      (contDiff_const.prodMk contDiff_id).contDiffOn
    simpa only [Function.comp_def, affineMetric_zero, affineScalar_zero] using hB.comp hpath hzero
  intro p hp
  have hpS := hS.mem_nhds hp
  have hQ := faceKomarDensity_affine_smooth (c := c) hS hg hm hX hp (hd p hp) a b
  let F (z : ℝ × Four) := faceKomarDensity c (affineMetric g u.1 z.1) X a b z.2
  have hD : ContDiffAt ℝ 1 (fun z => fderiv ℝ F z (1,0)) (0,p) :=
    (hQ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hD' : ContDiffAt ℝ 1 (fun q : Four => fderiv ℝ F (0,q) (1,0)) p :=
    hD.comp p ((contDiff_const.prodMk contDiff_id).contDiffAt)
  have hVar : ContDiffAt ℝ 1 (faceKomarVariation c g u.1 X a b) p := by
    apply hD'.congr_of_eventuallyEq
    filter_upwards [hS.mem_nhds hp] with q hq
    have hQq := faceKomarDensity_affine_smooth (c := c) hS hg hm hX hq (hd q hq) a b
    exact (parameter_slice_derivative (hQq.differentiableAt two_ne_zero)).deriv
  have hXc (i : Index) := faceVectorComponent_contDiffAt
    ((hX.contDiffAt hpS).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)) i
  have hΘc (i : Index) := ((hΘ i).contDiffAt hpS).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  exact (hVar.add (((hXc a).mul (hΘc b)).sub ((hXc b).mul (hΘc a)))).contDiffWithinAt

private theorem faceCut_spatialDerivative {F : Function4} {x : Space3}
    (hF : DifferentiableAt ℝ F (0,x)) (i : Axis) :
    partialD (fun y => F (0,y)) i x = d4 F i.succ (0,x) := by
  change fderiv ℝ (F ∘ (fun y : Space3 => ((0 : ℝ), y))) x (axis i) = _
  rw [fderiv_comp x hF ((differentiableAt_const (c := (0 : ℝ))).prodMk differentiableAt_id)]
  rw [(hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) x).fderiv]
  rfl

/-- The radial charge with the actual angular measure on the areal sphere
in transverse coordinates `(s,x)`, where `s = 0` on the face and `x = r n`. -/
def faceKomarSphericalCharge (c : Constants) (g : Metric4) (φ : Function4)
    (u : Source) (X : Four → Four) (r : ℝ) : ℝ :=
  r ^ 2 * ∫ n : Angle, ∑ i : Axis, n.val i * faceKomarCutDensity c g φ u X 0 i.succ
    (0, r • n.val) ∂solid

private theorem faceSpatialCurrent_cutoff {v : Vector3} {K U : Set Space3}
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hv : ∀ i, ContDiffOn ℝ 1 (v i) U) :
    ∃ χ : Space3 → ℝ,
      let w : Vector3 := fun i x => χ x * v i x
      QG.Geometry.Current w ∧ (∀ x ∉ U, χ x = 0) ∧
        ∀ i : Axis, ∀ x ∈ K, w i =ᶠ[𝓝 x] v i := by
  obtain ⟨A, hA, hKA, hcA⟩ := normal_exists_closure_subset hK hU hKU
  obtain ⟨B, hB, hAB, hcB⟩ := normal_exists_closure_subset isClosed_closure hU hcA
  obtain ⟨χ, hχ, _, hsχ, hχ_one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 1) hB
      (isClosed_closure : IsClosed (closure A)) hAB
  let w : Vector3 := fun i x => χ x * v i x
  have hzero {x : Space3} (hx : x ∉ U) : (fun _ : Space3 => (0 : ℝ)) =ᶠ[𝓝 x] χ := by
    have houtside : x ∈ (closure B)ᶜ := fun hxB => hx (hcB hxB)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds houtside] with y hy
    have hny : y ∉ Function.support χ := fun hyχ => hy (subset_closure (hsχ ▸ hyχ))
    have hχy : χ y = 0 := by simpa only [Function.notMem_support] using hny
    exact hχy.symm
  have hw : QG.Geometry.Current w := by
    intro i
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.mul ((hv i).contDiffAt (hU.mem_nhds hx))
    · have he : (fun _ : Space3 => (0 : ℝ)) =ᶠ[𝓝 x] w i := by
        filter_upwards [hzero hx] with y hy
        simp [w, ← hy]
      exact contDiffAt_const.congr_of_eventuallyEq he.symm
  have hsame (i : Axis) {x : Space3} (hx : x ∈ K) : w i =ᶠ[𝓝 x] v i := by
    filter_upwards [hA.mem_nhds (hKA hx)] with y hy
    simp [w, (hχ_one y).mp (subset_closure hy)]
  exact ⟨χ, hw, fun _ hx => (hzero hx).self_of_nhds.symm, fun i _ hx => hsame i hx⟩

/-- Integrating a locally smooth spatial divergence over the closed-radius
band, with the outer endpoint dropped from the volume integral, gives the
difference of the outward cut fluxes. The field only needs to exist with
the stated regularity in a neighborhood of the band. -/
theorem faceSpatialDivergence_integral_annulus {v : Vector3} {U : Set Space3}
    {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) (hU : IsOpen U)
    (hband : closedBall (0 : Space3) R \ ball 0 δ ⊆ U)
    (hv : ∀ i, ContDiffOn ℝ 1 (v i) U) :
    (∫ x in ball (0 : Space3) R \ ball 0 δ, QG.Geometry.divergence v x) =
      QG.Geometry.surfaceFlux v R - QG.Geometry.surfaceFlux v δ := by
  let K := closedBall (0 : Space3) R \ ball 0 δ
  obtain ⟨χ, hw, _, hsame⟩ := faceSpatialCurrent_cutoff
    (isClosed_closedBall.sdiff isOpen_ball : IsClosed K) hU hband hv
  let w : Vector3 := fun i x => χ x * v i x
  have hdiv {x : Space3} (hx : x ∈ K) :
      QG.Geometry.divergence w x = QG.Geometry.divergence v x := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun D : Space3 →L[ℝ] ℝ => D (axis i)) (hsame i x hx).fderiv_eq
  have hflux {r : ℝ} (hrδ : δ ≤ r) (hrR : r ≤ R) :
      QG.Geometry.surfaceFlux w r = QG.Geometry.surfaceFlux v r := by
    unfold QG.Geometry.surfaceFlux QG.Geometry.normalComponent
    congr 1
    apply integral_congr_ae
    filter_upwards with n
    have hnorm : ‖r • n.val‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (hδ.le.trans hrδ),
        mem_sphere_zero_iff_norm.mp n.property, mul_one]
    have hx : r • n.val ∈ K := by
      simp [K, Metric.mem_closedBall, Metric.mem_ball, hnorm, hrδ, hrR]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (n.val i * ·) (hsame i _ hx).self_of_nhds
  have hcont : Continuous (QG.Geometry.divergence w) :=
    continuous_finsetSum _ (fun i _ => QG.Geometry.partialD_continuous (hw i) i)
  have hint : IntegrableOn (QG.Geometry.divergence w) (ball (0 : Space3) R) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space3) R)).mono_set
      ball_subset_closedBall
  rw [setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball)
    (fun x hx => (hdiv ⟨ball_subset_closedBall hx.1, hx.2⟩).symm),
    setIntegral_sdiff measurableSet_ball hint (ball_subset_ball hδR),
    QG.Geometry.divergence_ball_local hw (hδ.trans_le hδR),
    QG.Geometry.divergence_ball_local hw hδ, hflux hδR le_rfl, hflux le_rfl hδR]

/-- A tangential current contributes no net divergence over the complete
spherical band. The endpoint assumptions require zero normal components. -/
theorem faceSpatialDivergence_tangential_integral {v : Vector3} {U : Set Space3}
    {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R) (hU : IsOpen U)
    (hband : closedBall (0 : Space3) R \ ball 0 δ ⊆ U)
    (hv : ∀ i, ContDiffOn ℝ 1 (v i) U)
    (hInner : ∀ n : Angle, QG.Geometry.normalComponent v δ n = 0)
    (hOuter : ∀ n : Angle, QG.Geometry.normalComponent v R n = 0) :
    (∫ x in ball (0 : Space3) R \ ball 0 δ, QG.Geometry.divergence v x) = 0 := by
  rw [faceSpatialDivergence_integral_annulus hδ hδR hU hband hv]
  simp [QG.Geometry.surfaceFlux, hInner, hOuter]

/-- At each positive regular radius the angular divergence of a tangential
spatial current has zero integral against the actual solid-angle measure.
The smooth field need only be given on an open neighborhood of the cut. -/
theorem faceSpatialDivergence_tangential_solid {v : Vector3} {U : Set Space3}
    {r : ℝ} (hr : 0 < r) (hU : IsOpen U)
    (hSphere : sphere (0 : Space3) r ⊆ U)
    (hv : ∀ i, ContDiffOn ℝ 1 (v i) U)
    (hTan : ∀ x ∈ U, (∑ i : Axis, x i * v i x) = 0) :
    (∫ n : Angle, QG.Geometry.divergence v (r • n.val) ∂solid) = 0 := by
  obtain ⟨χ, hw, hZero, hEq⟩ := faceSpatialCurrent_cutoff isClosed_sphere hU hSphere hv
  let w : Vector3 := fun i x => χ x * v i x
  have hT (x : Space3) : (∑ i : Axis, x i * w i x) = 0 := by
    by_cases hx : x ∈ U
    · calc
        (∑ i : Axis, x i * w i x) = χ x * ∑ i : Axis, x i * v i x := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [w]; ring
        _ = 0 := by rw [hTan x hx, mul_zero]
    · simp [w, hZero x hx]
  have hNormal {t : ℝ} (ht : 0 < t) (n : Angle) :
      QG.Geometry.normalComponent w t n = 0 := by
    have h := hT (t • n.val)
    simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at h
    exact (mul_eq_zero.mp h).resolve_left ht.ne'
  have hCont : Continuous (QG.Geometry.divergence w) :=
    continuous_finsetSum _ fun i _ => QG.Geometry.partialD_continuous (hw i) i
  let G (t : ℝ) : ℝ := t ^ 2 * ∫ n : Angle, QG.Geometry.divergence w (t • n.val) ∂solid
  have hGc : Continuous G := by
    have hF : Continuous (fun z : ℝ × Angle => QG.Geometry.divergence w (z.1 • z.2.val)) :=
      hCont.comp (continuous_fst.smul continuous_snd.subtype_val)
    have hCompact : IsCompact (univ : Set Angle) := by
      let : CompactSpace Angle := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)
      exact isCompact_univ
    have hG := continuous_parametric_integral_of_continuous
      (μ := QG.Geometry.angular)
      (f := fun t (n : Angle) => QG.Geometry.divergence w (t • n.val)) hF hCompact
    simp only [setIntegral_univ] at hG
    exact (continuous_id.pow _).mul hG
  have hPrimitive : (fun t : ℝ => ∫ a in (0 : ℝ)..t, G a) =ᶠ[𝓝 r] (fun _ => 0) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    have ht' : 0 < t := ht
    have hBall := QG.Geometry.divergence_ball_local hw ht'
    rw [QG.Geometry.surfaceFlux, show (∫ n, QG.Geometry.normalComponent w t n
      ∂QG.Geometry.angular) = 0 by simp [hNormal ht']] at hBall
    simpa only [G, ← polar_ball hCont ht', mul_zero] using hBall
  have hD := intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable 0 r)
    hGc.stronglyMeasurable.stronglyMeasurableAtFilter hGc.continuousAt
  have hGzero : G r = 0 := hD.deriv.symm.trans (hPrimitive.deriv_eq.trans (deriv_const r 0))
  have hIntW : (∫ n : Angle, QG.Geometry.divergence w (r • n.val) ∂solid) = 0 :=
    (mul_eq_zero.mp hGzero).resolve_left (pow_ne_zero _ hr.ne')
  refine (integral_congr_ae (.of_forall fun n => ?_)).trans hIntW
  have hn : r • n.val ∈ sphere (0 : Space3) r := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr.le,
      mem_sphere_zero_iff_norm.mp n.property, mul_one]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (fun D : Space3 →L[ℝ] ℝ => D (axis i)) (hEq i _ hn).fderiv_eq.symm

/-- The literal gauge current, with the Lie direction in its second argument, gives the
outer charge minus the inner charge before attaching the ADM orientation sign of the face
chart. -/
theorem faceLagrangeCurrent_lie_spherical_endpoints {c : Constants} {g : Metric4}
    {φ : Function4} {u : Source} {X : Four → Four} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) S)
    (hgs : ∀ q ∈ S, (g q).IsSymm) (hus : ∀ q ∈ S, (u.1 q).IsSymm)
    (hφ : ContDiffOn ℝ ∞ φ S) (hψ : ContDiffOn ℝ ∞ u.2 S)
    (hX : ContDiffOn ℝ ∞ X S) (hd : ∀ q ∈ S, (g q).det < 0)
    {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R)
    (hband : ∀ x ∈ closedBall (0 : Space3) R \ ball 0 δ, (0,x) ∈ S)
    (hsol : ∀ x ∈ ball (0 : Space3) R \ ball 0 δ, fieldEq c g φ (0,x) = 0)
    (hlin : ∀ x ∈ ball (0 : Space3) R \ ball 0 δ,
      (covariantEulerVariation c g φ u).1 (0,x) = 0) :
    (∫ x in ball (0 : Space3) R \ ball 0 δ,
      einsteinScalarLagrangeCurrent c g φ u (movePoints g φ (0, 0) X) 0 (0,x)) =
        faceKomarSphericalCharge c g φ u X R - faceKomarSphericalCharge c g φ u X δ := by
  let K := faceKomarCutDensity c g φ u X
  let v : Vector3 := fun i x => K 0 i.succ (0,x)
  let U := (fun x : Space3 => ((0 : ℝ),x)) ⁻¹' S
  have hU : IsOpen U := hS.preimage (continuous_const.prodMk continuous_id)
  have hpath : ContDiffOn ℝ 1 (fun x : Space3 => ((0 : ℝ), x)) U :=
    (contDiff_const.prodMk contDiff_id).contDiffOn
  have hK := faceCut_smooth (c := c) hS hg hm hφ hψ hX hd
  have hv (i : Axis) : ContDiffOn ℝ 1 (v i) U :=
    (hK 0 i.succ).comp hpath (fun _ hx => hx)
  have hdiag : K 0 0 = 0 := by
    funext p
    have h := faceKomarCutDensity_skew c g φ u X 0 0 p
    change K 0 0 p = - K 0 0 p at h
    change K 0 0 p = 0
    linarith
  have hpoint (x : Space3) (hx : x ∈ ball (0 : Space3) R \ ball 0 δ) :
      einsteinScalarLagrangeCurrent c g φ u (movePoints g φ (0, 0) X) 0 (0,x) =
        QG.Geometry.divergence v x := by
    have hp := hband x ⟨ball_subset_closedBall hx.1, hx.2⟩
    rw [faceLagrangeCurrent_lie_komar hS hg hm hgs hus hφ hψ hX hd hp
      (hsol x hx) (hlin x hx), Fin.sum_univ_succ]
    change d4 (K 0 0) 0 (0,x) + (∑ i : Axis, d4 (K 0 i.succ) i.succ (0,x)) = _
    have hz : d4 (K 0 0) 0 (0,x) = 0 := by rw [hdiag]; simp [d4]
    rw [hz, zero_add, QG.Geometry.divergence]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (faceCut_spatialDerivative (((hK 0 i.succ).contDiffAt (hS.mem_nhds hp)).differentiableAt
      one_ne_zero) i).symm
  rw [setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) hpoint,
    faceSpatialDivergence_integral_annulus hδ hδR hU hband hv]
  rfl

/-- The normalized transverse chart induces the negative increasing-radius
orientation on the future face and the positive one on the past face. -/
theorem faceKomar_transverseSign (future : Bool) {α ψ β s : ℝ}
    (hα : 0 < α) (hψ : 0 < ψ) (hs : s ≠ 0) :
    let a := α / ψ ^ 2
    let d := if future then -a else a
    let tN := (2 * α ^ 2 * s)⁻¹
    let rN := tN * (-d - β)
    let rR := s * (d - β)
    (SignType.sign (tN * rR - rN * s) : ℝ) = if future then -1 else 1 := by
  dsimp only
  rw [faceWard_transverseDeterminant future (β := β) hα hψ hs]
  have hP : 0 < α * ψ ^ 2 := mul_pos hα (pow_pos hψ _)
  cases future
  · change (SignType.sign (1 / (α * ψ ^ 2)) : ℝ) = 1
    rw [sign_pos (div_pos one_pos hP)]
    rfl
  · change (SignType.sign (-1 / (α * ψ ^ 2)) : ℝ) = -1
    rw [sign_neg (div_neg_of_neg_of_pos (by norm_num) hP)]
    rfl

private theorem faceCurrent_sub_right {g : Metric4} {φ : Function4}
    {u v w : Source} {S : Set Four} {p : Four} (c : Constants)
    (hS : IsOpen S) (hp : p ∈ S) (hD : (g p).det < 0)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S) (hφ : ContDiffOn ℝ ∞ φ S)
    (hu : SmoothSpatialCurrentDirection u S)
    (hv : SmoothSpatialCurrentDirection v S) (hw : SmoothSpatialCurrentDirection w S) :
    einsteinScalarLagrangeCurrent c g φ u (v - w) 0 p =
      einsteinScalarLagrangeCurrent c g φ u v 0 p -
      einsteinScalarLagrangeCurrent c g φ u w 0 p := by
  have hn := hS.mem_nhds hp
  have hEntry {f : Function4} (hf : ContDiffOn ℝ ∞ f S) : DifferentiableAt ℝ f p :=
    (hf.contDiffAt hn).differentiableAt (by simp)
  have hLine (v w : Source) (hv : SmoothSpatialCurrentDirection v S)
      (hw : SmoothSpatialCurrentDirection w S) :=
    lagrangeCurrent_eq_jetPair (u := v) (v := w) c 0
      (fun i j => hEntry (hg i j)) (fun i j => hEntry (hv.1 i j))
      (fun i j => hEntry (hw.1 i j)) (hEntry hφ) (hEntry hv.2.1) (hEntry hw.2.1) hD
  have hvw : SmoothSpatialCurrentDirection (v - w) S :=
    ⟨fun i j => (hv.1 i j).sub (hw.1 i j), hv.2.1.sub hw.2.1,
      fun q hq => (hv.2.2 q hq).sub (hw.2.2 q hq)⟩
  have hMat {U : Source} (hU : SmoothSpatialCurrentDirection U S) :
      ContDiffAt ℝ 1 U.1 p :=
    contDiffAt_metric_iff.mpr fun i j => ((hU.1 i j).contDiffAt hn).of_le (by simp)
  rw [hLine u (v - w) hu hvw, hLine u v hu hv, hLine u w hu hw]
  rw [firstJet_sub (hMat hv) (hMat hw) (hEntry hv.2.1) (hEntry hw.2.1), map_sub]
  simp_rw [jetBoundary_sub]
  have hSub := fderiv_fun_sub
    (jetBoundary_differentiable c (firstJet g φ p) (firstJet v.1 v.2 p) hD 0)
    (jetBoundary_differentiable c (firstJet g φ p) (firstJet w.1 w.2 p) hD 0)
  have hEval := congrArg (fun L : FirstJet →L[ℝ] ℝ => L (firstJet u.1 u.2 p)) hSub
  change
    fderiv ℝ (fun Y => jetBoundary c Y (firstJet v.1 v.2 p) 0 -
      jetBoundary c Y (firstJet w.1 w.2 p) 0) (firstJet g φ p) (firstJet u.1 u.2 p) =
      fderiv ℝ (fun Y => jetBoundary c Y (firstJet v.1 v.2 p) 0) (firstJet g φ p) (firstJet u.1 u.2 p) -
      fderiv ℝ (fun Y => jetBoundary c Y (firstJet w.1 w.2 p) 0) (firstJet g φ p) (firstJet u.1 u.2 p)
    at hEval
  linear_combination hEval

private theorem faceCurrent_integrableOn_annulus {c : Constants} {g : Metric4}
    {φ : Function4} {u v : Source} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hd : ∀ q ∈ S, (g q).det < 0) (hφ : ContDiffOn ℝ ∞ φ S)
    (hu : SmoothSpatialCurrentDirection u S) (hv : SmoothSpatialCurrentDirection v S)
    {δ R : ℝ}
    (hband : ∀ x ∈ closedBall (0 : Space3) R \ ball 0 δ, (0,x) ∈ S) :
    IntegrableOn (fun x => einsteinScalarLagrangeCurrent c g φ u v 0 (0,x))
      (ball (0 : Space3) R \ ball 0 δ) := by
  have hCont := (einsteinScalarLagrangeCurrent_smooth (c := c) hS hg hd hφ hu.1 hu.2.1
    hv.1 hv.2.1 0).continuousOn
  have hPath : Continuous (fun x : Space3 => ((0 : ℝ),x)) := continuous_const.prodMk continuous_id
  exact ((hCont.comp hPath.continuousOn hband).integrableOn_compact
    ((isCompact_closedBall (0 : Space3) R).diff isOpen_ball)).mono_set
    fun _ hx => ⟨ball_subset_closedBall hx.1, hx.2⟩

/-- The signed normal cut measure in the normalized chart. The endpoint
formula uses the increasing areal radius and the original current order. -/
theorem faceLagrangeCurrent_lie_oriented_endpoints (future : Bool)
    {c : Constants} {g : Metric4} {φ : Function4}
    {u : Source} {X : Four → Four} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hgs : ∀ q ∈ S, (g q).IsSymm) (hφ : ContDiffOn ℝ ∞ φ S)
    (hu : SmoothSpatialCurrentDirection u S)
    (hX : ContDiffOn ℝ ∞ X S) (hd : ∀ q ∈ S, (g q).det < 0)
    {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R)
    (hband : ∀ x ∈ closedBall (0 : Space3) R \ ball 0 δ, (0,x) ∈ S)
    (hsol : ∀ x ∈ ball (0 : Space3) R \ ball 0 δ, fieldEq c g φ (0,x) = 0)
    (hlin : ∀ x ∈ ball (0 : Space3) R \ ball 0 δ,
      (covariantEulerVariation c g φ u).1 (0,x) = 0) :
    let ε : ℝ := if future then -1 else 1
    ε * (∫ x in ball (0 : Space3) R \ ball 0 δ,
      einsteinScalarLagrangeCurrent c g φ u (movePoints g φ (0, 0) X) 0 (0,x)) =
        ε * faceKomarSphericalCharge c g φ u X R - ε * faceKomarSphericalCharge c g φ u X δ := by
  dsimp only
  rw [faceLagrangeCurrent_lie_spherical_endpoints hS hg hu.1 hgs hu.2.2 hφ hu.2.1 hX hd
    hδ hδR hband hsol hlin, mul_sub]

/-- Moving the compact second argument first contributes its cut difference
with positive sign. The subsequent move of the smooth first argument contributes
the negative of its cut difference, evaluated against the already moved second
argument. Each cut difference uses the same ADM orientation. -/
theorem faceLagrangeCurrent_twoGauges_oriented_endpoints (future : Bool)
    {c : Constants} {g : Metric4} {φ : Function4}
    {u v u' v' : Source} {Xc Xs : Four → Four} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hgs : ∀ q ∈ S, (g q).IsSymm) (hφ : ContDiffOn ℝ ∞ φ S)
    (hu : SmoothSpatialCurrentDirection u S) (hv : SmoothSpatialCurrentDirection v S)
    (hu' : SmoothSpatialCurrentDirection u' S) (hv' : SmoothSpatialCurrentDirection v' S)
    (hXc : ContDiffOn ℝ ∞ Xc S) (hXs : ContDiffOn ℝ ∞ Xs S)
    (hc : EqOn (v' - v).1 (movePoints g φ (0, 0) Xc).1 S ∧
      EqOn (v' - v).2 (movePoints g φ (0, 0) Xc).2 S)
    (hs : EqOn (u' - u).1 (movePoints g φ (0, 0) Xs).1 S ∧
      EqOn (u' - u).2 (movePoints g φ (0, 0) Xs).2 S)
    (hd : ∀ q ∈ S, (g q).det < 0)
    {δ R : ℝ} (hδ : 0 < δ) (hδR : δ ≤ R)
    (hband : ∀ x ∈ closedBall (0 : Space3) R \ ball 0 δ, (0,x) ∈ S)
    (hsol : ∀ x ∈ ball (0 : Space3) R \ ball 0 δ, fieldEq c g φ (0,x) = 0)
    (hlinU : ∀ x ∈ ball (0 : Space3) R \ ball 0 δ,
      (covariantEulerVariation c g φ u).1 (0,x) = 0)
    (hlinV' : ∀ x ∈ ball (0 : Space3) R \ ball 0 δ,
      (covariantEulerVariation c g φ v').1 (0,x) = 0) :
    let ε : ℝ := if future then -1 else 1
    let ann := ball (0 : Space3) R \ ball 0 δ
    let flux (a b : Source) := ε * (∫ x in ann, einsteinScalarLagrangeCurrent c g φ a b 0 (0,x))
    let charge (a : Source) (X : Four → Four) :=
      ε * faceKomarSphericalCharge c g φ a X R - ε * faceKomarSphericalCharge c g φ a X δ
    flux u' v' = flux u v + charge u Xc - charge v' Xs := by
  intro ε ann flux charge
  have hEq {a b d : Source} (he : EqOn b.1 d.1 S ∧ EqOn b.2 d.2 S) :
      flux a b = flux a d := by
    dsimp only [flux]
    congr 1
    apply setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball)
    intro x hx
    have hn := hS.mem_nhds (hband x ⟨ball_subset_closedBall hx.1, hx.2⟩)
    have h1 : b.1 =ᶠ[𝓝 ((0 : ℝ),x)] d.1 := by
      filter_upwards [hn] with q hq
      exact he.1 hq
    have h2 : b.2 =ᶠ[𝓝 ((0 : ℝ),x)] d.2 := by
      filter_upwards [hn] with q hq
      exact he.2 hq
    exact congrFun (current_germ EventuallyEq.rfl EventuallyEq.rfl
      ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩ ⟨h1, h2⟩) 0
  have hC : flux u (v' - v) = charge u Xc := by
    rw [hEq hc]
    exact faceLagrangeCurrent_lie_oriented_endpoints future hS hg hgs hφ hu hXc hd
      hδ hδR hband hsol hlinU
  have hS' : flux v' (u' - u) = charge v' Xs := by
    rw [hEq hs]
    exact faceLagrangeCurrent_lie_oriented_endpoints future hS hg hgs hφ hv' hXs hd
      hδ hδR hband hsol hlinV'
  have hAdd {a b d : Source} (ha : SmoothSpatialCurrentDirection a S)
      (hb : SmoothSpatialCurrentDirection b S) (hsub : SmoothSpatialCurrentDirection d S) :
      flux a (b - d) = flux a b - flux a d := by
    dsimp only [flux]
    rw [setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball) (fun x hx =>
      have hp := hband x ⟨ball_subset_closedBall hx.1, hx.2⟩
      faceCurrent_sub_right c hS hp (hd _ hp) hg hφ ha hb hsub),
      integral_sub (faceCurrent_integrableOn_annulus hS hg hd hφ ha hb hband)
        (faceCurrent_integrableOn_annulus hS hg hd hφ ha hsub hband), mul_sub]
  have hSwap (a b : Source) : flux a b = -flux b a := by
    have h (x : Space3) :
        einsteinScalarLagrangeCurrent c g φ a b 0 (0,x) =
          -einsteinScalarLagrangeCurrent c g φ b a 0 (0,x) := by
      unfold einsteinScalarLagrangeCurrent
      ring
    simp only [flux, h, integral_neg, mul_neg]
  rw [hAdd hu hv' hv] at hC
  rw [hAdd hv' hu' hu, hSwap v' u', hSwap v' u] at hS'
  linarith only [hC, hS']

end QG.Scalar.Laboratory
