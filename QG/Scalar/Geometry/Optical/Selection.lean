import QG.Scalar.Measurements.Stations.Optics.StationOpticalSelection

/-! The analytic cell selection on the same two registered faces. -/

noncomputable section
open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open QG.Scalar.Measurements.Stations
open scoped Topology

namespace QG.Scalar.Geometry.Optical

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {τ : ℝ}

/-- One core, with its domain in normalized affine coordinates. The
identification applies to the actual chart selected for the marked pair,
at every admissible band in the chosen box. -/
structure Annulus (e : Canonical.Background x) (hχ : Completion χ) (τ : ℝ) where
  Z : StationCellCore
  Y : Set ℝ
  A : ℝ
  R : ℝ
  E : ℝ
  H : ℝ
  opened : IsOpen Y
  crossing : (5:ℝ)/6 ∈ Y
  inside : Y ⊆ Ioo 0 (7/8)
  positive : 0 < A ∧ 0 < R ∧ 0 < E ∧ 0 < H
  analytic : Z.Analytic (stationCellDomain Y A R E H)
  optical : ∀ {b ε cap : ℝ} {O : Set Param} {Q : Param × QuotientPoint → QuotientPoint}
    {u : Param} {B : SeedBox e hχ b τ u}, StationOpticalPair B (2*b) ε cap O Q →
    ∀ {y : ℝ} {I : Band}, StationCellPatch b y B.r I →
    MapsTo (stationCellParam c.G b) (stationCellRegion u y B.r)
      (stationCellDomain Y A R E H) → Z.optical B I Q

/-- The analytic odd potential and the prescribed smooth optical chart
use one common choice of shape, radius, amplitude and box. -/
theorem Annulus.select {hχ : Completion χ} (U : Annulus e hχ τ) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) (hRadius : e.radius ≤ G.base.radius)
    (ht : e.time ≤ G.time) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M)
    (hτ : 0 < τ) {cap : ℝ} (hcap : 0 < cap) :
    ∃ f : StationCellBasis 55, ∃ y ∈ U.Y, ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∃ (ε : ℝ) (O : Set Param) (Q : Param × QuotientPoint → QuotientPoint),
        StationOpticalDomain e χ τ ε O Q ∧
        ∃ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
          ∃ B : SeedBox e hχ b τ (Real.pi*c.G*η^2,a), B.r = r ∧
            Nonempty (StationOpticalPair B (2*b) ε cap O Q) ∧
            Nonempty (StationCellChoice (stationCellMatrix 9 U.Z.wave f)
              (stationCellDomain U.Y U.A U.R U.E U.H) c.G b (Real.pi*c.G*η^2,a) y B.r) ∧
            ∃ I, StationCellPatch b y B.r I ∧ U.Z.optical B I Q := by
  obtain ⟨hA,hR,hE,hH⟩ := U.positive
  obtain ⟨f,y,hy,h⟩ := stationCellSelect c.gravity U.opened ⟨_,U.crossing⟩
    hA hR hE hH (U.analytic.wave 9)
  refine ⟨f,y,hy,?_⟩
  filter_upwards [h,prescribed_optical_pair hχ G hFlow hLift hSize hRadius ht hGreen hτ hcap]
    with a ha hBox
  obtain ⟨ε,O,Q,hQ,hB⟩ := hBox
  refine ⟨ε,O,Q,hQ,(ha.and_eventually hB).mono ?_⟩
  rintro b ⟨hb,hb'⟩
  filter_upwards [hb,hb'] with η hη hη'
  filter_upwards [hη,hη'] with r hr hr'
  obtain ⟨B,rfl,⟨P⟩⟩ := hr'
  obtain ⟨T⟩ := hr
  obtain ⟨I,hI⟩ := stationCellPatch B.spans.1 (U.inside hy) B.positive.1
  exact ⟨B,rfl,⟨P⟩,⟨T⟩,I,hI,U.optical P hI T.inside⟩

end QG.Scalar.Geometry.Optical
