import QG.Scalar.Measurements.NullFaces.Charts.FaceCoordinateNoether
import QG.Scalar.Fields.Peierls.WaitMomentumParameterJets

/-! Infinitesimal transport of the literal Einstein–scalar boundary potential. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Fields
open QG.Scalar.Geometry.Gauge (jacobian pullMetric SmoothMatrix matrixOf d4_coord linear_expansion
  matrixD_apply coordinate_apply)
open private const add sub mul div_const sum det inv_entry coordinate metricMul
  from QG.Scalar.Fields.Peierls.WaitEulerParameterJets
open private sqrt from QG.Scalar.Fields.Peierls.WaitMomentumParameterJets
open private d4_coordinate_of_smooth lie_entry_smooth from QG.Scalar.Fields.Peierls.WaitGaugeEulerCovariance
open private admBump_exists admBump_smul from QG.Scalar.Integration.Charts.ProperGaugeMetricMomentum
open private boundaryFlux_direction_germ symmetric_bumpExtension from QG.Scalar.Integration.Charts.CurrentCovariance
open private einsteinScalarBoundaryFlux_background_germ from QG.Scalar.Fields.Slices.WaitSourceReciprocity
open private det_affine_hasDerivAt from QG.Scalar.Geometry.Spacetime.MetricDifferential
open private parameter_det_smooth from QG.Scalar.Fields.Peierls.WaitAffineRegularity

set_option autoImplicit false
set_option maxHeartbeats 2000000

private abbrev Param := ℝ × Four

private theorem faceBoundaryFlux_sameParameterTangent {c : Constants} {O : Set Param}
    (hO : IsOpen O) {A B M N : Param → Tensor} {F G U V : Param → ℝ}
    (hA : ∀ i j, SameParameterTangent O (fun z => A z i j) (fun z => B z i j))
    (hM : ∀ i j, SameParameterTangent O (fun z => M z i j) (fun z => N z i j))
    (hF : SameParameterTangent O F G) (hU : SameParameterTangent O U V)
    (hDA : ∀ z ∈ O, (A z).det < 0) (hDB : ∀ z ∈ O, (B z).det < 0) (a : Index) :
    SameParameterTangent O
      (fun z => einsteinScalarBoundaryFlux c (fun q => A (z.1,q)) (fun q => F (z.1,q))
        (fun q => M (z.1,q), fun q => U (z.1,q)) a z.2)
      (fun z => einsteinScalarBoundaryFlux c (fun q => B (z.1,q)) (fun q => G (z.1,q))
        (fun q => N (z.1,q), fun q => V (z.1,q)) a z.2) := by
  have hI := inv_entry hA (fun z hz => (hDA z hz).ne) (fun z hz => (hDB z hz).ne)
  have hMass := sqrt (sub (const (O := O) 0) (det hA))
    (fun z hz => by simpa only [zero_sub] using neg_pos.mpr (hDA z hz))
    (fun z hz => by simpa only [zero_sub] using neg_pos.mpr (hDB z hz))
  let num {C D : Param → Tensor}
      (h : ∀ i j, SameParameterTangent O (fun z => C z i j) (fun z => D z i j))
      (b i j : Index) := sub (add (coordinate hO (h b j) i) (coordinate hO (h b i) j))
        (coordinate hO (h i j) b)
  let hRaise := metricMul (metricMul hI hM) hI
  let hΓ (r i j : Index) :=
    div_const (sum (s := Finset.univ) fun b _ => add (mul (sub (const 0) (hRaise r b)) (num hA b i j))
      (mul (hI r b) (num hM b i j))) 2
  simpa only [einsteinScalarBoundaryFlux, massElement, zero_sub,
    connectionVariation, num, connectionNumerator, matrixD_apply, raise, Matrix.neg_apply,
    hΓ, hRaise] using mul hMass (sub (mul (const c.gamma⁻¹)
    (sub (sum (s := Finset.univ) fun i _ => sum (s := Finset.univ) fun j _ => mul (hI i j) (hΓ a j i))
      (sum (s := Finset.univ) fun i _ => sum (s := Finset.univ) fun j _ => mul (hI i a) (hΓ j j i))))
    (mul hU (sum (s := Finset.univ) fun j _ => mul (hI a j) (coordinate hO hF j))))

private theorem faceBoundaryFlux_pullMetric_on {c : Constants} {g : Metric4}
    {φ : Function4} {u : Source} {f : Four → Four} {S T : Set Four}
    (hS : IsOpen S) (hT : IsOpen T) {p : Four} (hp : p ∈ T) (hx : f p ∈ S)
    (hf : ContDiffOn ℝ 2 f T)
    (hg : ∀ i j, ContDiffOn ℝ 1 (fun q => g q i j) S)
    (hu : ∀ i j, ContDiffOn ℝ 1 (fun q => u.1 q i j) S)
    (hφ : ContDiffOn ℝ 1 φ S)
    (hgs : ∀ q ∈ S, (g q).IsSymm) (hus : ∀ q ∈ S, (u.1 q).IsSymm)
    (hJ : 0 < (jacobian f p).det) (hD : (g (f p)).det ≠ 0) (a : Index) :
    einsteinScalarBoundaryFlux c (pullMetric f g) (φ ∘ f)
      (pullMetric f u.1, u.2 ∘ f) a p =
      (jacobian f p).det * ∑ b, (jacobian f p)⁻¹ a b * einsteinScalarBoundaryFlux c g φ u b (f p) := by
  obtain ⟨b, hb⟩ := admBump_exists hT hp
  obtain ⟨d, hd⟩ := admBump_exists hS hx
  let F : Four → Four := fun q => b q • f q
  let G : Metric4 := fun q => d q • g q
  let Φ : Function4 := fun q => d q • φ q
  let U : Source := (fun q => d q • u.1 q, fun q => d q • u.2 q)
  have hFC : ContDiff ℝ 2 F := admBump_smul hT hf b hb
  have hGC : SmoothMatrix 1 G := fun i j => admBump_smul hS (hg i j) d hd
  have hUC : SmoothMatrix 1 U.1 := fun i j => admBump_smul hS (hu i j) d hd
  have hΦC : ContDiff ℝ 1 Φ := admBump_smul hS hφ d hd
  have hGs : ∀ q, (G q)ᵀ = G q := symmetric_bumpExtension d hd fun q hq => (hgs q hq).eq
  have hUs : ∀ q, (U.1 q)ᵀ = U.1 q := symmetric_bumpExtension d hd fun q hq => (hus q hq).eq
  have hFe : F =ᶠ[𝓝 p] f := b.eventuallyEq_one.mono fun q hq => by simp [F, hq]
  have hJg : jacobian F =ᶠ[𝓝 p] jacobian f := hFe.fderiv.fun_comp matrixOf
  have hF₀ : F p = f p := hFe.eq_of_nhds
  have hFx : Tendsto F (𝓝 p) (𝓝 (f p)) := hF₀ ▸ hFC.continuous.continuousAt
  have he {E : Type} [MulAction ℝ E] (H : Four → E) :
      (fun q => d q • H q) =ᶠ[𝓝 (f p)] H := d.eventuallyEq_one.mono fun q hq => by
    change (d q : ℝ) = 1 at hq
    simp only [hq, one_smul]
  have hComp {E : Type} {A B : Four → E} (heq : A =ᶠ[𝓝 (f p)] B) : A ∘ F =ᶠ[𝓝 p] B ∘ f :=
    (heq.comp_tendsto hFx).trans (hFe.fun_comp B)
  have hPull {A B : Metric4} (heq : A =ᶠ[𝓝 (f p)] B) :
      pullMetric F A =ᶠ[𝓝 p] pullMetric f B := by
    filter_upwards [hJg, hComp heq] with q hD hA
    change A (F q) = B (f q) at hA
    simp only [pullMetric, hD, hA]
  have hGe : G =ᶠ[𝓝 (f p)] g := he g
  have hD' : (G (F p)).det ≠ 0 := by rw [hF₀, hGe.eq_of_nhds]; exact hD
  have h := congrFun (QG.Scalar.Integration.einsteinScalarBoundaryFlux_pullMetric c hFC hGC hUC hΦC hGs hUs
    (hJg.eq_of_nhds ▸ hJ) hD') a
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, hJg.eq_of_nhds, hF₀] at h
  have hR (j : Index) : einsteinScalarBoundaryFlux c G Φ U j (f p) =
      einsteinScalarBoundaryFlux c g φ u j (f p) :=
    (einsteinScalarBoundaryFlux_background_germ (he g) (he φ) j).trans
      (boundaryFlux_direction_germ (he u.1) (he u.2) j)
  have hL : einsteinScalarBoundaryFlux c (pullMetric F G) (Φ ∘ F)
      (pullMetric F U.1, U.2 ∘ F) a p =
      einsteinScalarBoundaryFlux c (pullMetric f g) (φ ∘ f) (pullMetric f u.1, u.2 ∘ f) a p :=
    (einsteinScalarBoundaryFlux_background_germ (hPull (he g)) (hComp (he φ)) a).trans
      (boundaryFlux_direction_germ (hPull (he u.1)) (hComp (he u.2)) a)
  simpa only [hL, hR] using h

private theorem hasDerivAt_faceDensity_pullback {X : Four → Four} {T : Index → Function4}
    {p : Four} (hX : DifferentiableAt ℝ X p) (hT : ∀ b, DifferentiableAt ℝ (T b) p) (a : Index) :
    HasDerivAt (fun t : ℝ => (jacobian (affineGaugeMap X t) p).det *
      ∑ b, (jacobian (affineGaugeMap X t) p)⁻¹ a b * T b (affineGaugeMap X t p))
      (faceVectorDensityLie X T a p) 0 := by
  let J (t : ℝ) := jacobian (affineGaugeMap X t) p
  let D := jacobian X p
  have hJ (t : ℝ) : J t = 1 + t • D := Matrix.ext fun i j => jacobian_affineGaugeMap hX t i j
  have hJ₀ : J 0 = 1 := by rw [hJ, zero_smul, add_zero]
  have hI (b : Index) : HasDerivAt (fun t : ℝ => (J t)⁻¹ a b) (-D a b) 0 := by
    simpa only [hJ, raise, inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.neg_apply] using
      hasDerivAt_inverseMetric_entry (1 : Tensor) D (by simp) a b
  have hdet : HasDerivAt (fun t : ℝ => (J t).det) D.trace 0 := by
    simpa only [hJ, Matrix.det_one, inv_one, Matrix.one_mul, one_mul] using
      det_affine_hasDerivAt (1 : Tensor) D (by simp)
  have hmove (b : Index) : HasDerivAt (fun t : ℝ => T b (affineGaugeMap X t p))
      (∑ k, at4 (X p) k * d4 (T b) k p) 0 := by
    have h := (hT b).hasFDerivAt.comp_hasDerivAt_of_eq 0 (affineGaugeMap_hasDerivAt X p)
      (affineGaugeMap_zero X p).symm
    simpa only [Function.comp_def, linear_expansion (fderiv ℝ (T b) p) (X p), d4, smul_eq_mul] using h
  have h := hdet.fun_mul (HasDerivAt.fun_sum (u := Finset.univ) fun b _ => (hI b).fun_mul (hmove b))
  have hδ (f : Index → ℝ) : (∑ b, (1 : Tensor) a b * f b) = f a := by
    simpa only [Matrix.mulVec, dotProduct] using congrFun (Matrix.one_mulVec f) a
  have hD (i j : Index) : D i j = d4 (fun q => at4 (X q) i) j p := by
    simpa only [D, Function.comp_def, coordinate_apply] using (d4_coord hX i j).symm
  have hRate : D.trace * (∑ b, (J 0)⁻¹ a b * T b (affineGaugeMap X 0 p)) +
      (J 0).det * (∑ b, (-D a b * T b (affineGaugeMap X 0 p) +
        (J 0)⁻¹ a b * ∑ k, at4 (X p) k * d4 (T b) k p)) = faceVectorDensityLie X T a p := by
    simp only [hJ₀, inv_one, Matrix.det_one, one_mul, affineGaugeMap_zero, Finset.sum_add_distrib,
      hδ, Matrix.trace, Matrix.diag_apply, hD, faceVectorDensityLie, Fin.sum_univ_four]
    ring
  exact hRate ▸ h

private theorem faceGaugeFamily_sameTangent {X : Four → Four} {k : Metric4} {f : Function4}
    {S : Set Four} (hS : IsOpen S) (hX : ContDiffOn ℝ ∞ X S)
    (hk : ∀ i j, ContDiffOn ℝ ∞ (fun q => k q i j) S) (hf : ContDiffOn ℝ ∞ f S) :
    let χ := affineGaugeMap X
    let U : Set Param := (Prod.snd ⁻¹' S) ∩ (fun z : Param => χ z.1 z.2) ⁻¹' S
    let L := movePoints k f (0, 0) X
    (∀ i j, SameParameterTangent U (fun z => pullMetric (χ z.1) k z.2 i j)
      (fun z => affineMetric k L.1 z.1 z.2 i j)) ∧
    SameParameterTangent U (fun z => f (χ z.1 z.2)) (fun z => affineScalar f L.2 z.1 z.2) := by
  intro χ U L
  let Y (z : Param) := χ z.1 z.2
  let J (z : Param) := jacobian (χ z.1) z.2
  have hto : MapsTo Prod.snd U S := fun _ hz => hz.1
  have hY : ContDiffOn ℝ ∞ Y U :=
    contDiff_snd.contDiffOn.add (contDiff_fst.contDiffOn.smul (hX.comp contDiff_snd.contDiffOn hto))
  have hYs : MapsTo Y U S := fun _ hz => hz.2
  have hXd (q : Four) (hq : q ∈ S) : DifferentiableAt ℝ X q :=
    (hX.contDiffAt (hS.mem_nhds hq)).differentiableAt (by simp)
  have hJ (i j : Index) : ContDiffOn ℝ ∞ (fun z => J z i j) U := by
    have h := (contDiffOn_const (c := (1 : Tensor) i j)).add (contDiff_fst.contDiffOn.mul
      ((d4_coordinate_of_smooth hS hX i j).comp contDiff_snd.contDiffOn hto))
    exact h.congr fun z hz => jacobian_affineGaugeMap (hXd z.2 hz.1) z.1 i j
  have hJ₀ (q : Four) (hq : q ∈ S) : J (0,q) = 1 := by
    ext i j
    simp only [J, χ, jacobian_affineGaugeMap (hXd q hq), zero_mul, add_zero]
  have hkL (i j : Index) : ContDiffOn ℝ ∞ (fun q => L.1 q i j) S := by
    simpa only [L, movePoints, zero_add] using lie_entry_smooth hS hk hX i j
  have hfL : ContDiffOn ℝ ∞ L.2 S := by
    simpa only [L, movePoints, Pi.zero_apply, zero_add] using
      (hf.fderiv_of_isOpen hS (by simp)).clm_apply hX
  constructor
  · intro i j
    have hP : ContDiffOn ℝ ∞ (fun z => pullMetric (χ z.1) k z.2 i j) U := by
      simp only [pullMetric, Matrix.mul_apply, Matrix.transpose_apply]
      exact ContDiffOn.sum (s := Finset.univ) fun a _ => (ContDiffOn.sum (s := Finset.univ) fun b _ =>
        (hJ b i).mul ((hk b a).comp hY hYs)).mul (hJ a j)
    have hA : ContDiffOn ℝ ∞ (fun z : Param => affineMetric k L.1 z.1 z.2 i j) U :=
      ((hk i j).comp contDiff_snd.contDiffOn hto).add
        (contDiff_fst.contDiffOn.mul ((hkL i j).comp contDiff_snd.contDiffOn hto))
    refine ⟨hP, hA, ?_, ?_⟩
    · intro q hq
      change ((J (0,q))ᵀ * k (Y (0,q)) * J (0,q)) i j = _
      simp only [hJ₀ q hq.1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Y, χ,
        affineGaugeMap_zero, affineMetric_zero]
    · intro q hq
      have hkD (r s : Index) := ((hk r s).contDiffAt (hS.mem_nhds hq.1)).differentiableAt (by simp)
      have hZero (r s : Index) : DifferentiableAt ℝ (fun _ : Four => (0 : Tensor) r s) q :=
        differentiableAt_const _
      have h := affineGaugePullMetric_hasDerivAt (φ := f) (V := (0, 0)) hkD hZero (hXd q hq.1) i j
      have hA' : HasDerivAt (fun t : ℝ => affineMetric k L.1 t q i j) (L.1 q i j) 0 :=
        hasDerivAt_affine_value (k q i j) (L.1 q i j)
      have hZeroMetric (t : ℝ) : affineMetric k 0 t = k := by
        change k + t • (0 : Metric4) = k
        rw [smul_zero, add_zero]
      exact ⟨L.1 q i j, by simpa only [χ, hZeroMetric] using h, hA'⟩
  · have hA : ContDiffOn ℝ ∞ (fun z : Param => affineScalar f L.2 z.1 z.2) U :=
      (hf.comp contDiff_snd.contDiffOn hto).add
        (contDiff_fst.contDiffOn.mul (hfL.comp contDiff_snd.contDiffOn hto))
    refine ⟨hf.comp hY hYs, hA, fun q _ => by simp only [χ, affineGaugeMap_zero, affineScalar_zero], ?_⟩
    intro q hq
    have h := affineGaugePullScalar_hasDerivAt (g := k) (V := (0, 0)) (X := X)
      ((hf.contDiffAt (hS.mem_nhds hq.1)).differentiableAt (by simp))
      (differentiableAt_const (c := (0 : ℝ)))
    have hA' : HasDerivAt (fun t : ℝ => affineScalar f L.2 t q) (L.2 q) 0 :=
      hasDerivAt_affine_value (f q) (L.2 q)
    exact ⟨L.2 q, by simpa only [Y, χ, affineScalar, Prod.snd_zero, Pi.zero_apply, mul_zero,
      add_zero] using h, hA'⟩

/-- Changing coordinates in both slots of the potential gives the Lie derivative of its
vector density. This identity is off shell. -/
theorem hasDerivAt_faceBoundaryFlux_transport {c : Constants} {g : Metric4}
    {φ : Function4} {u : Source} {X : Four → Four} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) S)
    (hgs : ∀ q ∈ S, (g q).IsSymm) (hus : ∀ q ∈ S, (u.1 q).IsSymm)
    (hφ : ContDiffOn ℝ ∞ φ S) (hψ : ContDiffOn ℝ ∞ u.2 S)
    (hX : ContDiffOn ℝ ∞ X S) (hd : ∀ q ∈ S, (g q).det < 0) {p : Four} (hp : p ∈ S)
    (a : Index) :
    let V := movePoints g φ (0, 0) X
    let W := movePoints u.1 u.2 (0, 0) X
    HasDerivAt (fun t : ℝ => einsteinScalarBoundaryFlux c (affineMetric g V.1 t)
      (affineScalar φ V.2 t) (affineMetric u.1 W.1 t, affineScalar u.2 W.2 t) a p)
      (faceVectorDensityLie X (einsteinScalarBoundaryFlux c g φ u) a p) 0 := by
  intro V W
  let χ := affineGaugeMap X
  let S₀ : Set Param := Prod.snd ⁻¹' S
  let Y (z : Param) := χ z.1 z.2
  let U := S₀ ∩ Y ⁻¹' S
  have hS₀ : IsOpen S₀ := hS.preimage continuous_snd
  have hY : ContDiffOn ℝ ∞ Y S₀ := contDiff_snd.contDiffOn.add
    (contDiff_fst.contDiffOn.smul (hX.comp contDiff_snd.contDiffOn (fun _ hz => hz)))
  have hU : IsOpen U := hY.continuousOn.isOpen_inter_preimage hS₀ hS
  have hpU : ((0 : ℝ), p) ∈ U := ⟨hp, by simpa only [mem_preimage, Y, χ, affineGaugeMap_zero] using hp⟩
  have hXd : DifferentiableAt ℝ X p := (hX.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hj (t : ℝ) : jacobian (χ t) p = 1 + t • jacobian X p :=
    Matrix.ext fun i j => jacobian_affineGaugeMap hXd t i j
  obtain ⟨hA, hF⟩ := faceGaugeFamily_sameTangent hS hX hg hφ
  obtain ⟨hM, hV⟩ := faceGaugeFamily_sameTangent hS hX hm hψ
  let A (z : Param) := pullMetric (χ z.1) g z.2
  let B (z : Param) := affineMetric g V.1 z.1 z.2
  let U₁ := U ∩ (fun z => (A z).det) ⁻¹' Iio 0
  let O := U₁ ∩ (fun z => (B z).det) ⁻¹' Iio 0
  have hA' (i j : Index) : SameParameterTangent U (fun z => A z i j) (fun z => B z i j) := hA i j
  have hU₁ : IsOpen U₁ := (parameter_det_smooth (fun i j => (hA' i j).left)).continuousOn
    |>.isOpen_inter_preimage hU isOpen_Iio
  have hO : IsOpen O := ((parameter_det_smooth (fun i j => (hA' i j).right)).mono
    inter_subset_left).continuousOn.isOpen_inter_preimage hU₁ isOpen_Iio
  have hA₀ : A (0,p) = g p := by
    change (jacobian (χ 0) p)ᵀ * g (χ 0 p) * jacobian (χ 0) p = _
    simp only [hj, zero_smul, add_zero, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      χ, affineGaugeMap_zero]
  have hpO : ((0 : ℝ),p) ∈ O := ⟨⟨hpU, by simpa only [mem_preimage, mem_Iio, hA₀] using hd p hp⟩,
    by simpa only [mem_preimage, mem_Iio, B, affineMetric_zero] using hd p hp⟩
  have hOU : O ⊆ U := fun _ hz => hz.1.1
  have h_mono {F G : Param → ℝ} (h : SameParameterTangent U F G) : SameParameterTangent O F G :=
    ⟨h.left.mono hOU, h.right.mono hOU, fun q hq => h.base q (hOU hq), fun q hq => h.rate q (hOU hq)⟩
  have hTang := faceBoundaryFlux_sameParameterTangent (c := c) hO (fun i j => h_mono (hA' i j))
    (fun i j => h_mono (hM i j)) (h_mono hF) (h_mono hV) (fun _ hz => hz.1.2) (fun _ hz => hz.2) a
  obtain ⟨d, hPull, hAffine⟩ := hTang.rate p hpO
  have hθ (b : Index) : DifferentiableAt ℝ (einsteinScalarBoundaryFlux c g φ u b) p := by
    obtain ⟨P, hP, hzero, hSmooth⟩ := einsteinScalarBoundaryFlux_parameter_smooth (c := c)
      hS hg hd hφ hm hψ hm hψ b
    have h := (hSmooth.contDiffAt (hP.mem_nhds (hzero p hp))).comp p
      ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffAt
    simpa only [Function.comp_def, affineMetric_zero, affineScalar_zero] using h.differentiableAt (by simp)
  have hDensity := hasDerivAt_faceDensity_pullback hXd hθ a
  have hJpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < (jacobian (χ t) p).det := by
    simp_rw [hj]
    have h := det_affine_hasDerivAt (1 : Tensor) (jacobian X p) (by simp)
    exact continuousAt_const.eventually_lt h.continuousAt (by simp)
  have hImage : ∀ᶠ t in 𝓝 (0 : ℝ), χ t p ∈ S := by
    have h := (affineGaugeMap_hasDerivAt X p).continuousAt
    have hLocal : ∀ᶠ q in 𝓝 (χ 0 p), q ∈ S := by
      rw [show χ 0 p = p from affineGaugeMap_zero X p]
      exact hS.mem_nhds hp
    exact h.eventually hLocal
  have hChart (t : ℝ) : ContDiffOn ℝ 2 (χ t) S :=
    contDiffOn_id.add ((hX.of_le (by simp)).const_smul t)
  have hEq : (fun t : ℝ => einsteinScalarBoundaryFlux c (pullMetric (χ t) g) (φ ∘ χ t)
      (pullMetric (χ t) u.1, u.2 ∘ χ t) a p) =ᶠ[𝓝 0]
      fun t => (jacobian (χ t) p).det * ∑ b, (jacobian (χ t) p)⁻¹ a b *
        einsteinScalarBoundaryFlux c g φ u b (χ t p) := by
    filter_upwards [hJpos, hImage] with t ht hx
    exact faceBoundaryFlux_pullMetric_on hS hS hp hx (hChart t)
      (fun i j => (hg i j).of_le (by simp)) (fun i j => (hm i j).of_le (by simp))
      (hφ.of_le (by simp)) hgs hus ht (hd _ hx).ne a
  have hd' := hPull.unique (hDensity.congr_of_eventuallyEq hEq)
  exact hd' ▸ hAffine

/-- A homogeneous direction paired with a pure coordinate direction gives the exact current
as the divergence of the skew Komar cut density. -/
theorem faceLagrangeCurrent_lie_komar {c : Constants} {g : Metric4}
    {φ : Function4} {u : Source} {X : Four → Four} {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hm : ∀ i j, ContDiffOn ℝ ∞ (fun q => u.1 q i j) S)
    (hgs : ∀ q ∈ S, (g q).IsSymm) (hus : ∀ q ∈ S, (u.1 q).IsSymm)
    (hφ : ContDiffOn ℝ ∞ φ S) (hψ : ContDiffOn ℝ ∞ u.2 S)
    (hX : ContDiffOn ℝ ∞ X S) (hd : ∀ q ∈ S, (g q).det < 0) {p : Four} (hp : p ∈ S)
    (hsol : fieldEq c g φ p = 0) (hlin : (covariantEulerVariation c g φ u).1 p = 0)
    (a : Index) : einsteinScalarLagrangeCurrent c g φ u (movePoints g φ (0, 0) X) a p =
      ∑ b, d4 (faceKomarCutDensity c g φ u X a b) b p := by
  have hpS := hS.mem_nhds hp
  have h₂ {f : Function4} (hf : ContDiffOn ℝ ∞ f S) : ContDiffAt ℝ 2 f p :=
    (hf.contDiffAt hpS).of_le (by simp)
  have hLower := faceMetricScalarRicciVariation_zero (fun i j => h₂ (hg i j))
    (fun i j => h₂ (hm i j)) (h₂ hφ) (h₂ hψ) (hgs p hp) (hd p hp) hsol hlin
  exact faceLagrangeCurrent_lie_of_transport hS hg hm hgs hus hφ hψ hX hd hp hsol hLower
    (faceBoundaryFlux_divergence_zero hS hg hm hgs (hus p hp) hφ hψ hd hp hsol hLower) a
    (hasDerivAt_faceBoundaryFlux_transport hS hg hm hgs hus hφ hψ hX hd hp a)

end QG.Scalar.Laboratory
