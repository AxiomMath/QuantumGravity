import QG.Scalar.Measurements.Area.Focusing.AreaFocusingExtendedRayScreen
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingCanonicalParseval

/-! The canonical sourced comparison on the original rays with open extensions. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition
  QG.Canonical.AreaSource
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private signedRay_metric_symmetric shape_at_positive_radius shapeVariation_of_path
  from QG.Scalar.Measurements.Area.Focusing.AreaFocusingShapeVariation
open private weakBundle_round_shape_zero from QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedTaylor
open private radialVariation_from_extension FocusingTensorFiber.of_hasDerivAt
  from QG.Scalar.Measurements.Area.Focusing.AreaFocusingRadialVariation
open private radialVariation_readScalar_hasDerivAt radialVariation_readTensor_hasDerivAt
  from QG.Scalar.Measurements.Area.Focusing.AreaFocusingReadCommutation
open private radialVariation_continuous_extension rayFocusingRadial_integral_of_angular_hasSum
  from QG.Scalar.Measurements.Area.Focusing.AreaFocusingRadialParseval
open private kappa_ne_zero from QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngular

set_option maxHeartbeats 600000 in
private theorem weakBundle_shapeRadialVariation_fiber_of_extension {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    {f : Amp} {U : ℝ → Rays} (hBundle : QG.Canonical.Null.WeakBundle e H I Y f U)
    (hf : SmoothEnergy (toEnergy c f)) {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (C : ℝ × Space3 × ℝ → Mat3)
    (hC : ∀ p ∈ Icc (-ρ) ρ ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 I.B,
      ContDiffAt ℝ 3 C p)
    (t : ℝ) (ht : t ∈ Ioo 0 I.B) :
    let g := fun a : ℝ => metricPath c e.lift (e.flow (a • toEnergy c f))
    let A := fun (n : Angle) r => deriv (fun a => shape (g a) (U a) n.val r) 0
    (∀ a ∈ Ioo (-ρ) ρ, ∀ n : Angle, ∀ r ∈ Ioo 0 (I.B+η),
      C (a,n.val,r) = shape (g a) (U a) n.val r) →
    Continuous (fun n => deriv (A n) t) ∧
      ∀ n : Angle, FocusingTensorFiber n (deriv (A n) t) := by
  intro g A hMatch
  have hb : 0 < I.B := ht.1.trans ht.2
  have hZero : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith,hρ⟩
  obtain ⟨_,_,_,hSky⟩ := hBundle.2.1
  obtain ⟨δ,hδ,hJoint,_⟩ := hSky I.B hb
  have hZeroSky : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith,hδ⟩
  have hFirst (n : Angle) (r : ℝ) (hr : r ∈ Ioc 0 I.B) : FocusingTensorFiber n (A n r) := by
    let shapePath : ℝ → Mat3 := fun a => shape (g a) (U a) n.val r
    have hn := mem_sphere_zero_iff_norm.mp n.property
    have hr' : r ∈ Ioo 0 (I.B+η) := ⟨hr.1,by linarith [hr.2]⟩
    have hSlice : ContDiffAt ℝ 3 (fun a : ℝ => (a,n.val,r)) 0 :=
      contDiffAt_id.prodMk (contDiffAt_const.prodMk contDiffAt_const)
    have hCE : ContDiffAt ℝ 3 (fun a : ℝ => C (a,n.val,r)) 0 :=
      (hC (0,n.val,r) ⟨Ioo_subset_Icc_self hZero,n.property,Ioc_subset_Icc_self hr⟩).comp 0 hSlice
    have hPD : DifferentiableAt ℝ shapePath 0 := by
      apply (hCE.differentiableAt (by norm_num)).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hZero] with a ha
      exact (hMatch a ha n r hr').symm
    let q (a : ℝ) : ℝ × Space3 × ℝ := (a,n.val,r)
    have hq : Continuous q := continuous_id.prodMk (continuous_const.prodMk continuous_const)
    have hMap : MapsTo q (Ioo (-δ) δ)
        (Ioo (-δ) δ ×ˢ ({m : Space3 | 0 < ‖m‖} ×ˢ Icc 0 I.B)) :=
      fun _ ha => ⟨ha,show 0 < ‖n.val‖ from hn.symm ▸ zero_lt_one,Ioc_subset_Icc_self hr⟩
    have hRay : ContinuousAt (fun a => U a n.val r) 0 :=
      (((hJoint 0).2.1.continuousOn.comp hq.continuousOn hMap) 0 hZeroSky).continuousAt
        (isOpen_Ioo.mem_nhds hZeroSky)
    have hSym := signedRay_metric_symmetric e hf hRay
    have hNear : ∀ᶠ a in 𝓝 (0 : ℝ), (shapePath a).IsSymm ∧
        Project n.val * shapePath a = shapePath a + Project n.val - 1 ∧ (shapePath a).det = 1 := by
      filter_upwards [hSym,(hBundle.2.2 I.B hb).1] with a ha hGeo
      obtain ⟨_,_,_,_,hCone⟩ := hGeo.2
      exact shape_at_positive_radius n ha ((hCone n.val hn).2.2.2 r hr).1
    have hVac : shapePath 0 = 1 := weakBundle_round_shape_zero hBundle n (t := r) hr.1
    obtain ⟨hSymmetric,hLeft,hRight,hTrace,_,_⟩ :=
      shapeVariation_of_path n hVac hPD hNear
    exact ⟨hSymmetric,hLeft,hRight,hTrace⟩
  obtain ⟨hDiff,hCont⟩ := radialVariation_from_extension hρ hη
    (fun a n r => shape (g a) (U a) n r) C hC hMatch t (Ioo_subset_Ioc_self ht)
  refine ⟨hCont,fun n => FocusingTensorFiber.of_hasDerivAt n (hDiff n).hasDerivAt ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact hFirst n r (Ioo_subset_Ioc_self hr)

set_option maxHeartbeats 600000 in
private theorem weakBundle_focusing_hasSum_of_shape_extension {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    {f : Amp} {U : ℝ → Rays} (hBundle : QG.Canonical.Null.WeakBundle e H I Y f U)
    (hf : SmoothEnergy (toEnergy c f))
    (hScalar : (Submodule.span ℝ (range (focusingScalarModeLp H))).topologicalClosure = ⊤)
    (hTensor : (Submodule.span ℝ (range (focusingTensorModeLp H))).topologicalClosure = ⊤)
    {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (C : ℝ × Space3 × ℝ → Mat3)
    (hC : ∀ p ∈ Icc (-ρ) ρ ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 I.B,
      ContDiffAt ℝ 3 C p)
    (φExt : ℝ × Space3 × ℝ → ℝ)
    (hExt : ∀ p ∈ Icc (-ρ) ρ ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 I.B,
      ContDiffAt ℝ 3 φExt p)
    (t : ℝ) (ht : t ∈ Ioo 0 I.B) :
    let y := toEnergy c f
    let g := fun a : ℝ => metricPath c e.lift (e.flow (a • y))
    let φ := fun a : ℝ => scalarPath (e.flow (a • y))
    let s₀ := fun (n : Space3) r => deriv (fun a => φ a (U a n r)) 0
    let A₀ := fun (n : Space3) r => deriv (fun a => shape (g a) (U a) n r) 0
    let s := fun n => deriv (s₀ n) t
    let A := fun n => deriv (A₀ n) t
    (∀ a ∈ Ioo (-ρ) ρ, ∀ n : Angle, ∀ r ∈ Ioo 0 (I.B+η), φExt (a,n.val,r) = φ a (U a n.val r)) →
    (∀ a ∈ Ioo (-ρ) ρ, ∀ n : Angle, ∀ r ∈ Ioo 0 (I.B+η),
      C (a,n.val,r) = shape (g a) (U a) n.val r) →
    HasSum (fun j => (deriv (fun r => Y j r / r) t)^2)
      (∫ n : Angle, rayFocusingQuadratic c (s n.val) (A n.val) ∂solid) := by
  intro y g φ s₀ A₀ s A hMatch hCMatch
  have hb : 0 < I.B := ht.1.trans ht.2
  obtain ⟨hA,hFiber⟩ := weakBundle_shapeRadialVariation_fiber_of_extension
    hBundle hf hρ hη C hC t ht hCMatch
  have hs : Continuous (fun n : Angle => s n.val) :=
    (radialVariation_from_extension hρ hη (fun a n r => φ a (U a n r)) φExt hExt hMatch
      t (Ioo_subset_Ioc_self ht)).2
  have hComm (j : ModeIndex) : HasDerivAt
      (fun r => if j.type = .scalar then readScalar H j (fun n => s₀ n r)
        else readTensor H j (fun n => A₀ n r) / c.kappa)
      (if j.type = .scalar then readScalar H j s else readTensor H j A / c.kappa) t := by
    by_cases hj : j.type = .scalar
    · simp only [hj,ite_true]
      exact radialVariation_readScalar_hasDerivAt hρ hη H j
        (fun a n r => φ a (U a n r)) φExt hExt hMatch t ht
    · simp only [hj,ite_false]
      exact (radialVariation_readTensor_hasDerivAt hρ hη H hj
        (fun a n r => shape (g a) (U a) n r) C hC hCMatch t ht).div_const c.kappa
  let mat : Mat3 ≃L[ℝ] (Axis → Axis → ℝ) :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv.symm
  have hAentry (i j : Axis) : Continuous (fun n : Angle => A n.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (mat.continuous.comp hA))
  have hCoefficients (j : ModeIndex) :
      deriv (fun r => Y j r / r) t =
        if j.type = .scalar then readScalar H j s else readTensor H j A / c.kappa := by
    apply (HasDerivAt.congr_of_eventuallyEq (hComm j) ?_).deriv
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    have hTrace := (hBundle.2.2 I.B hb).2 r (Ioo_subset_Ioc_self hr) j
    by_cases hj : j.type = .scalar
    · have h := show r * readScalar H j (fun n => s₀ n r) = Y j r by
        simpa only [variationTrace,hj,ite_true] using hTrace
      rw [ite_eq_left hj,← h,mul_div_cancel_left₀ _ hr.1.ne']
    · have h := show r / c.kappa * readTensor H j (fun n => A₀ n r) = Y j r by
        simpa only [variationTrace,hj,ite_false] using hTrace
      rw [ite_eq_right hj,← h]
      field_simp [hr.1.ne',kappa_ne_zero c]
  simpa only [hCoefficients] using
    rayFocusingQuadratic_hasSum_angularReads c H hScalar hTensor s A hs hAentry hFiber

set_option maxHeartbeats 800000 in
/-- Open ray and metric extensions give the signed sourced comparison on
the original physical rays and the full canonical angular basis. -/
theorem areaSource_focusing_of_extended_rays_canonical {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {I : Band} {Y : Profile} {S : Set Species}
    (B : QG.Canonical.Null.FlatInverse e QG.Scalar.Barriers.modes I)
    (w : Field x) (hY : B.Admitted Y)
    (hS : chosen S Y) {factors : Factors x} (hAssigned : Assigned x factors)
    (a : Shear c) (T : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary T b)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {O : Set ((ℝ × Space3) × ℝ)} (hO : IsOpen O)
    (hBox : ∀ v ∈ Icc (-ε) ε, ∀ n : Angle, ∀ t ∈ Icc 0 (I.B+η), ((v,n.val),t) ∈ O)
    {F : ((ℝ × Space3) × ℝ) → Four} {G : ((ℝ × Space3) × ℝ) → Tensor}
    (φExt : ℝ × Space3 × ℝ → ℝ)
    (hExt : ∀ p ∈ Icc (-ε) ε ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 I.B,
      ContDiffAt ℝ 3 φExt p) :
    let y := toEnergy c (B.test Y)
    let U := B.bundle Y
    let g := fun v : ℝ => metricPath c e.lift (e.flow (v • y))
    let φ := fun v : ℝ => scalarPath (e.flow (v • y))
    let D := QG.Canonical.Null.loss e I (B.test Y) U
    ContDiffOn ℝ 5 F O →
    (∀ p ∈ O, 0 < p.2 → F p = U p.1.1 p.1.2 p.2) →
    (∀ v ∈ Icc (-ε) ε, ∀ n : Angle, F ((v,n.val),0) = U v n.val 0) →
    (∀ i j, ContDiffOn ℝ 3 (fun p => G p i j) O) →
    (∀ v ∈ Icc (-ε) ε, ∀ n : Angle, ∀ t ∈ Ioo 0 (I.B+η),
      G ((v,n.val),t) = g v (U v n.val t)) →
    (∀ v ∈ Ioo (-ε) ε, ∀ n : Angle, ∀ t ∈ Ioo 0 (I.B+η),
      φExt (v,n.val,t) = φ v (U v n.val t)) →
    Sourced w I S Y B.test ∧ ContDiffAt ℝ 2 D 0 ∧
      iteratedDeriv 2 D 0 / 2 = coefficient c I Y ∧
      Tendsto (B.areaLoss Y) atTop (𝓝 (coefficient c I Y)) ∧
      ∃ K > (0 : ℝ), Remainder D (coefficient c I Y) K ∧
        ∀ᶠ L : ℝ in atTop, |B.areaLoss Y L - coefficient c I Y| ≤ K/L := by
  intro y U g φ D hF hAgree hVertex hG hGMatch hScalarMatch
  have hBundle : QG.Canonical.Null.WeakBundle e QG.Scalar.Barriers.modes I Y (B.test Y) U := B.traces Y hY.1 hY.2
  obtain ⟨⟨ρ,hρ,hρε,C,hC,hCMatch⟩,hRadius,⟨DI,DR,hDI,hDR,hBound⟩,hArea⟩ :=
    weakBundle_focusing_of_extended_rays hBundle hε hη hO hBox hF hAgree hVertex hG hGMatch
  have hExtC (p : ℝ × Space3 × ℝ)
      (hp : p ∈ Icc (-ρ) ρ ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 I.B) :
      ContDiffAt ℝ 3 φExt p :=
    hExt p ⟨⟨(neg_le_neg hρε).trans hp.1.1,hp.1.2.trans hρε⟩,hp.2⟩
  have hφMatch (v : ℝ) (hv : v ∈ Ioo (-ρ) ρ) (n : Angle) (t : ℝ) (ht : t ∈ Ioo 0 (I.B+η)) :
      φExt (v,n.val,t) = φ v (U v n.val t) :=
    hScalarMatch v ⟨(neg_le_neg hρε).trans_lt hv.1,hv.2.trans_le hρε⟩ n t ht
  obtain ⟨Ms,MA,Ds,DA,hMs,hMA,hDs,hDA,hs,hA,hTaylor⟩ :=
    weakBundle_focusing_scalar_shape_taylor hBundle hρ hη φExt C hExtC hC hφMatch hCMatch
  obtain ⟨hReg,hW⟩ := weakBundle_focusing_radial_regular_of_radius hBundle hRadius
  let s (n : Angle) t := deriv (fun r => deriv (fun v => φ v (U v n.val r)) 0) t
  let A (n : Angle) t := deriv (fun r => deriv (fun v => shape (g v) (U v) n.val r) 0) t
  obtain ⟨sExt,hsExt,hsMatch⟩ := radialVariation_continuous_extension hρ hη
    (fun v n r => φ v (U v n r)) φExt hExtC hφMatch
  obtain ⟨AExt,hAExt,hAMatch⟩ := radialVariation_continuous_extension hρ hη
    (fun v n r => shape (g v) (U v) n r) C hC hCMatch
  obtain ⟨hRad,hAngularInt,hAngular⟩ := rayFocusingRadial_integral_of_angular_hasSum c I Y hY.1
    s A sExt AExt hsExt hAExt
    (fun n t ht => hsMatch n t (Ioo_subset_Ioc_self ht))
    (fun n t ht => hAMatch n t (Ioo_subset_Ioc_self ht))
    (fun t ht => weakBundle_focusing_hasSum_of_shape_extension hBundle hY.2
      focusingScalarModeLp_dense_modes focusingTensorModeLp_dense_modes hρ hη
      C hC φExt hExtC t ht hφMatch hCMatch)
  obtain ⟨K,hK,hRem⟩ :=
    weakBundle_focusing_remainder_of_density_estimates hBundle s A hMs hMA hDs hDA hDI hDR
      hs hA hRad hAngularInt.aemeasurable hAngular hReg hW (by
        filter_upwards [hTaylor,hBound] with v hT hB
        intro n t ht
        exact ⟨(hT n t ht).1,(hT n t ht).2,(hB n t ht).1,(hB n t ht).2⟩)
  have hL := areaLoss_eventually_of_remainder B hRem
  have hLimit : Tendsto (B.areaLoss Y) atTop (𝓝 (coefficient c I Y)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hkL : Tendsto (fun L : ℝ => K/L) atTop (𝓝 (0 : ℝ)) := by
      simpa only [div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul K
    have hCoeff : coefficient c I Y = 8 * Real.pi * c.G * focus I Y := rfl
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (by
      simpa only [Real.norm_eq_abs,hCoeff] using hL) hkL
  exact ⟨areaSource_sourced_of_assigned B w hY.1 hS hAssigned a T b hBoundary,hArea,
    secondVariation_of_cubic_remainder hArea hRem,hLimit,K,hK,hRem,hL⟩

end QG.Scalar.Laboratory
