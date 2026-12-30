import QG.Scalar.Measurements.Area.Focusing.AreaFocusingHilbertParseval

/-! Fixed-radius Parseval for the actual matched signed rays. -/

noncomputable section
open Filter MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private radialVariation_from_extension from QG.Scalar.Measurements.Area.Focusing.AreaFocusingRadialVariation
open private kappa_ne_zero from QG.Scalar.Measurements.Area.Focusing.AreaFocusingAngular

set_option maxHeartbeats 600000 in
/-- On the interior of the original observation interval, the angular sum
is the quadratic focusing density. Completeness is needed for the supplied
harmonics, and the stated differentiated read is the radial commutation
on the actual signed first variations. -/
theorem weakBundle_focusing_hasSum_at_radius {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    {f : Amp} {U : ℝ → Rays} (hBundle : QG.Canonical.Null.WeakBundle e H I Y f U)
    (hf : SmoothEnergy (toEnergy c f))
    (hScalar : (Submodule.span ℝ (range (focusingScalarModeLp H))).topologicalClosure = ⊤)
    (hTensor : (Submodule.span ℝ (range (focusingTensorModeLp H))).topologicalClosure = ⊤)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    {O : Set ((ℝ × Space3) × ℝ)} (hO : IsOpen O)
    (hBox : ∀ a ∈ Icc (-ε) ε, ∀ n : Angle, ∀ t ∈ Icc 0 (I.B+η), ((a,n.val),t) ∈ O)
    (hRays : ContDiffOn ℝ 5 (fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2) O)
    (hMetric : ∀ i j, ContDiffOn ℝ 3 (fun p : (ℝ × Space3) × ℝ =>
      metricPath c e.lift (e.flow (p.1.1 • toEnergy c f)) (U p.1.1 p.1.2 p.2) i j) O)
    (φExt : ℝ × Space3 × ℝ → ℝ)
    (hExt : ∀ p ∈ Icc (-ε) ε ×ˢ Metric.sphere (0 : Space3) 1 ×ˢ Icc 0 I.B,
      ContDiffAt ℝ 3 φExt p)
    (t : ℝ) (ht : t ∈ Ioo 0 I.B) :
    let y := toEnergy c f
    let g := fun a : ℝ => metricPath c e.lift (e.flow (a • y))
    let φ := fun a : ℝ => scalarPath (e.flow (a • y))
    let s₀ := fun (n : Space3) r => deriv (fun a => φ a (U a n r)) 0
    let A₀ := fun (n : Space3) r => deriv (fun a => shape (g a) (U a) n r) 0
    let s := fun n => deriv (s₀ n) t
    let A := fun n => deriv (A₀ n) t
    (∀ a ∈ Ioo (-ε) ε, ∀ n : Angle, ∀ r ∈ Ioo 0 (I.B+η), φExt (a,n.val,r) = φ a (U a n.val r)) →
    (∀ j : ModeIndex, HasDerivAt
      (fun r => if j.type = .scalar then readScalar H j (fun n => s₀ n r)
        else readTensor H j (fun n => A₀ n r) / c.kappa)
      (if j.type = .scalar then readScalar H j s else readTensor H j A / c.kappa) t) →
    HasSum (fun j => (deriv (fun r => Y j r / r) t)^2)
      (∫ n : Angle, rayFocusingQuadratic c (s n.val) (A n.val) ∂solid) := by
  intro y g φ s₀ A₀ s A hMatch hComm
  have hb : 0 < I.B := ht.1.trans ht.2
  obtain ⟨_,hA,hFiber⟩ := weakBundle_shapeRadialVariation_fiber
    hBundle hf hε hη hO hBox hRays hMetric t ht
  have hs : Continuous (fun n : Angle => s n.val) :=
    (radialVariation_from_extension hε hη (fun a n r => φ a (U a n r)) φExt hExt hMatch
      t (Ioo_subset_Ioc_self ht)).2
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

end QG.Scalar.Laboratory
