import QG.Scalar.Measurements.Area.Focusing.AreaFocusingParityClosure
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingParityCoordinates
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingHilbertSourced

/-! Complete angular Parseval for the canonical sourced area comparison. -/

noncomputable section
open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition QG.Canonical.AreaSource
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.Scalar.Barriers (modes)

/-- The canonical tensor modes span the symmetric tangent trace-free
solid-angle (L²) space. -/
theorem focusingTensorModeLp_dense_modes :
    (Submodule.span ℝ (range (focusingTensorModeLp modes))).topologicalClosure = ⊤ :=
  focusingTensorModeLp_dense_of_coordinate_expansion focusingTensorMode_coordinate_span

/-- The sourced area comparison on regular signed rays uses the full
canonical scalar, polar and odd angular bases. -/
theorem areaSource_focusing_of_regular_rays_canonical {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {I : Band} {Y : Profile} {S : Set Species}
    (B : QG.Canonical.Null.FlatInverse e QG.Scalar.Barriers.modes I)
    (w : Field x) (hY : B.Admitted Y)
    (hS : chosen S Y) {factors : Factors x} (hAssigned : Assigned x factors)
    (a : Shear c) (T : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary T b)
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
  areaSource_focusing_of_regular_rays_modes B w hY hS hAssigned a T b hBoundary
    focusingTensorModeLp_dense_modes hε hη hO hBox φExt hExt

end QG.Scalar.Laboratory
