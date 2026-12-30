import QG.Scalar.Measurements.Area.Focusing.AreaFocusingRadialParseval
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedTaylor
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSourced

/-! The original sourced signed focusing estimate from the full angular expansion. -/

noncomputable section
open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition QG.Canonical.AreaSource
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option maxHeartbeats 800000 in
/-- The original assigned source, signed focusing remainder and area-loss
limit from the regular matched rays and a complete angular system. -/
theorem areaSource_focusing_of_regular_rays_hilbert {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile} {S : Set Species}
    (B : QG.Canonical.Null.FlatInverse e H I) (w : Field x) (hY : B.Admitted Y)
    (hS : chosen S Y) {factors : Factors x} (hAssigned : Assigned x factors)
    (a : Shear c) (T : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary T b)
    (hScalar : (Submodule.span ℝ (range (focusingScalarModeLp H))).topologicalClosure = ⊤)
    (hTensor : (Submodule.span ℝ (range (focusingTensorModeLp H))).topologicalClosure = ⊤)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {O : Set ((ℝ × Space3) × ℝ)} (hO : IsOpen O)
    (hBox : ∀ v ∈ Icc (-ε) ε, ∀ n : Angle, ∀ t ∈ Icc 0 (I.B+η), ((v,n.val),t) ∈ O)
    (φExt : ℝ × Space3 × ℝ → ℝ)
    (hExt : ∀ p ∈ Icc (-ε) ε ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 I.B,
      ContDiffAt ℝ 3 φExt p) :
    let y := toEnergy c (B.test Y)
    let U := B.bundle Y
    let g := fun v : ℝ => metricPath c e.lift (e.flow (v • y))
    let φ := fun v : ℝ => scalarPath (e.flow (v • y))
    let D := QG.Canonical.Null.loss e I (B.test Y) U
    ContDiffOn ℝ 5 (fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2) O →
    (∀ i j, ContDiffOn ℝ 3 (fun p : (ℝ × Space3) × ℝ =>
      g p.1.1 (U p.1.1 p.1.2 p.2) i j) O) →
    (∀ v ∈ Ioo (-ε) ε, ∀ n : Angle, ∀ t ∈ Ioo 0 (I.B+η),
      φExt (v,n.val,t) = φ v (U v n.val t)) →
    Sourced w I S Y B.test ∧ ContDiffAt ℝ 2 D 0 ∧
      iteratedDeriv 2 D 0 / 2 = coefficient c I Y ∧
      Tendsto (B.areaLoss Y) atTop (𝓝 (coefficient c I Y)) ∧
      ∃ K > (0 : ℝ), Remainder D (coefficient c I Y) K ∧
        ∀ᶠ L : ℝ in atTop, |B.areaLoss Y L - coefficient c I Y| ≤ K/L := by
  intro y U g φ D hRays hMetric hScalarMatch
  have hBundle : QG.Canonical.Null.WeakBundle e H I Y (B.test Y) U := B.traces Y hY.1 hY.2
  obtain ⟨⟨ρ,hρ,hρε,C,hC,hCMatch⟩,hRadius,⟨DI,DR,hDI,hDR,hBound⟩,hArea⟩ :=
    weakBundle_focusing_of_regular_rays hBundle hε hη hO hBox hRays hMetric
  have hExtC (p : ℝ × Space3 × ℝ)
      (hp : p ∈ Icc (-ρ) ρ ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 I.B) :
      ContDiffAt ℝ 3 φExt p :=
    hExt p ⟨⟨(neg_le_neg hρε).trans hp.1.1,hp.1.2.trans hρε⟩,hp.2⟩
  have hφMatch (v : ℝ) (hv : v ∈ Ioo (-ρ) ρ) (n : Angle) (t : ℝ) (ht : t ∈ Ioo 0 (I.B+η)) :
      φExt (v,n.val,t) = φ v (U v n.val t) :=
    hScalarMatch v ⟨(neg_le_neg hρε).trans_lt hv.1,hv.2.trans_le hρε⟩ n t ht
  obtain ⟨Ms,MA,Ds,DA,hMs,hMA,hDs,hDA,hs,hA,hTaylor⟩ :=
    weakBundle_focusing_scalar_shape_taylor hBundle hρ hη φExt C hExtC hC hφMatch hCMatch
  obtain ⟨hRad,hAngularInt,hAngular⟩ := weakBundle_focusing_radial_of_regular_rays
    hBundle hY.2 hY.1 hScalar hTensor hε hη hO hBox hRays hMetric φExt hExt hScalarMatch
  obtain ⟨hReg,hW⟩ := weakBundle_focusing_radial_regular_of_radius hBundle hRadius
  let s (n : Angle) t := deriv (fun r => deriv (fun v => φ v (U v n.val r)) 0) t
  let A (n : Angle) t := deriv (fun r => deriv (fun v => shape (g v) (U v) n.val r) 0) t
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

/-- For the constructed canonical harmonics, the checked scalar density
theorem leaves only completeness of the two tensor parities. -/
theorem areaSource_focusing_of_regular_rays_modes {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {I : Band} {Y : Profile} {S : Set Species}
    (B : QG.Canonical.Null.FlatInverse e QG.Scalar.Barriers.modes I)
    (w : Field x) (hY : B.Admitted Y)
    (hS : chosen S Y) {factors : Factors x} (hAssigned : Assigned x factors)
    (a : Shear c) (T : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary T b)
    (hTensor : (Submodule.span ℝ
      (range (focusingTensorModeLp QG.Scalar.Barriers.modes))).topologicalClosure = ⊤)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) {O : Set ((ℝ × Space3) × ℝ)} (hO : IsOpen O)
    (hBox : ∀ v ∈ Icc (-ε) ε, ∀ n : Angle, ∀ t ∈ Icc 0 (I.B+η), ((v,n.val),t) ∈ O)
    (φExt : ℝ × Space3 × ℝ → ℝ)
    (hExt : ∀ p ∈ Icc (-ε) ε ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 I.B,
      ContDiffAt ℝ 3 φExt p) :
    let y := toEnergy c (B.test Y)
    let U := B.bundle Y
    let g := fun v : ℝ => metricPath c e.lift (e.flow (v • y))
    let φ := fun v : ℝ => scalarPath (e.flow (v • y))
    let D := QG.Canonical.Null.loss e I (B.test Y) U
    ContDiffOn ℝ 5 (fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2) O →
    (∀ i j, ContDiffOn ℝ 3 (fun p : (ℝ × Space3) × ℝ =>
      g p.1.1 (U p.1.1 p.1.2 p.2) i j) O) →
    (∀ v ∈ Ioo (-ε) ε, ∀ n : Angle, ∀ t ∈ Ioo 0 (I.B+η),
      φExt (v,n.val,t) = φ v (U v n.val t)) →
    Sourced w I S Y B.test ∧ ContDiffAt ℝ 2 D 0 ∧
      iteratedDeriv 2 D 0 / 2 = coefficient c I Y ∧
      Tendsto (B.areaLoss Y) atTop (𝓝 (coefficient c I Y)) ∧
      ∃ K > (0 : ℝ), Remainder D (coefficient c I Y) K ∧
        ∀ᶠ L : ℝ in atTop, |B.areaLoss Y L - coefficient c I Y| ≤ K/L :=
  areaSource_focusing_of_regular_rays_hilbert B w hY hS hAssigned a T b hBoundary
    focusingScalarModeLp_dense_modes hTensor hε hη hO hBox φExt hExt

end QG.Scalar.Laboratory
