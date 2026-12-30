import QG.Scalar.Measurements.Area.Focusing.AreaFocusingMatchedParseval
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingReadCommutation

/-! Fixed-radius Parseval with the canonical read differentiation supplied by the regular lift. -/

noncomputable section
open MeasureTheory Set Matrix QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open private radialVariation_readScalar_hasDerivAt radialVariation_readTensor_hasDerivAt
  from QG.Scalar.Measurements.Area.Focusing.AreaFocusingReadCommutation

set_option maxHeartbeats 600000 in
/-- The original signed rays and composed scalar have fixed-radius Parseval
under the regular lift and completeness of the supplied angular modes.
The read of the radial derivative follows by compact domination in the
original solid-angle measure. -/
theorem weakBundle_focusing_hasSum_of_regular_rays {c : Constants} {x : Realized c}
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
    let s := fun n : Space3 => deriv (fun r => deriv (fun a => φ a (U a n r)) 0) t
    let A := fun n : Space3 => deriv (fun r => deriv (fun a => shape (g a) (U a) n r) 0) t
    (∀ a ∈ Ioo (-ε) ε, ∀ n : Angle, ∀ r ∈ Ioo 0 (I.B+η), φExt (a,n.val,r) = φ a (U a n.val r)) →
    HasSum (fun j => (deriv (fun r => Y j r / r) t)^2)
      (∫ n : Angle, rayFocusingQuadratic c (s n.val) (A n.val) ∂solid) := by
  intro y g φ s A hMatch
  obtain ⟨⟨ρ,hρ,_,T,hT,hTMatch⟩,_,_,_⟩ :=
    weakBundle_focusing_of_regular_rays hBundle hε hη hO hBox hRays hMetric
  refine weakBundle_focusing_hasSum_at_radius hBundle hf hScalar hTensor hε hη hO hBox
    hRays hMetric φExt hExt t ht hMatch fun j => ?_
  by_cases hj : j.type = .scalar
  · simp only [hj,ite_true]
    exact radialVariation_readScalar_hasDerivAt hε hη H j
      (fun a n r => φ a (U a n r)) φExt hExt hMatch t ht
  · simp only [hj,ite_false]
    exact (radialVariation_readTensor_hasDerivAt hρ hη H hj
      (fun a n r => shape (g a) (U a) n r) T hT hTMatch t ht).div_const c.kappa

end QG.Scalar.Laboratory
