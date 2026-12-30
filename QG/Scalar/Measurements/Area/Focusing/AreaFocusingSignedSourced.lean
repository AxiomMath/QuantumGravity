import QG.Scalar.Measurements.Area.Focusing.AreaFocusingOneSidedSourced
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedFields
import QG.Scalar.Measurements.Area.Focusing.AreaFocusingSignedFieldTrace

/-! The complete sourced comparison from the original signed field data. -/

noncomputable section
open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Recognition QG.Canonical.AreaSource
open QG.Canonical.BH.RegularFlow (coordinates)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

/-- The canonical sourced comparison from one joint signed date chart
for the original energy coordinates and sampled ADM corrections. -/
theorem areaSource_focusing_of_signedFields_canonical {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {I : Band} {Y : Profile} {S : Set Species}
    (B : QG.Canonical.Null.FlatInverse e QG.Scalar.Barriers.modes I)
    (w : Field x) (hY : B.Admitted Y)
    (hS : chosen S Y) {factors : Factors x} (hAssigned : Assigned x factors)
    (a : Shear c) (T : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = a.boundary T b)
    {η : ℝ} (hη : 0 < η) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hVac : ∀ t ∈ Icc 0 (I.B+2*η), (0,2*I.center-t) ∈ V) :
    let y := toEnergy c (B.test Y)
    let Z := fun q : ℝ × ℝ => e.flow (q.1 • y) q.2
    let D := QG.Canonical.Null.loss e I (B.test Y) (B.bundle Y)
    (∀ q ∈ V, X 7 (Z q)) →
    ContDiffOn ℝ 3 (coordinates 7 ∘ Z) V →
    ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × Space3 => (e.lift (Z p.1)).1.1 p.2) (V ×ˢ univ) →
    ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × Space3 => (e.lift (Z p.1)).2.1 p.2) (V ×ˢ univ) →
    (∀ i : Axis, ContDiffOn ℝ 3 (fun p : (ℝ × ℝ) × Space3 =>
      (e.lift (Z p.1)).2.2 i p.2) (V ×ˢ univ)) →
    Sourced w I S Y B.test ∧ ContDiffAt ℝ 2 D 0 ∧
      iteratedDeriv 2 D 0 / 2 = coefficient c I Y ∧
      Tendsto (B.areaLoss Y) atTop (𝓝 (coefficient c I Y)) ∧
      ∃ K > (0 : ℝ), Remainder D (coefficient c I Y) K ∧
        ∀ᶠ L : ℝ in atTop, |B.areaLoss Y L - coefficient c I Y| ≤ K/L := by
  intro y Z D hZ hCoord hu hN hShift
  let g := fun v : ℝ => metricPath c e.lift (e.flow (v • y))
  let φ := fun v : ℝ => scalarPath (e.flow (v • y))
  let U := B.bundle Y
  have hBundle : QG.Canonical.Null.WeakBundle e QG.Scalar.Barriers.modes I Y (B.test Y) U :=
    B.traces Y hY.1 hY.2
  have hb : 0 < I.B + 2*η := by unfold Band.B; linarith [I.inside.1, I.inside.2]
  obtain ⟨hm,hs⟩ := focusing_signedFields_contDiffOn e y hZ hCoord hu hN hShift
  obtain ⟨δ,hδ,N,hOpen,hSphere,hSub,hMetric,hScalar⟩ :=
    matchedSky_sample_signedFields (g := g) (φ := φ) hBundle.2.1 hBundle.1 hV hb hVac hm hs
  exact areaSource_focusing_of_oneSided_rays_canonical B w hY hS hAssigned a T b hBoundary
    hδ hη hOpen hSphere hSub hMetric hScalar

end QG.Scalar.Laboratory
