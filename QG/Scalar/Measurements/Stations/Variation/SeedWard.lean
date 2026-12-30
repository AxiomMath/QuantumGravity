import QG.Scalar.Measurements.Stations.Optics.StripPairing
import QG.Scalar.Measurements.Stations.Ward.WardRay

/-! One Green pair with the equatorial identity for every label.
The same construction covers the reference chart and the positive box. -/

noncomputable section
open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Fields QG.Scalar.Geometry

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b τ : ℝ} {z : Label} {χ : Test}

/-- The input to the two angular flux computations at t = 0. -/
def WardAtEquator (D : Canonical.Null.Diamond e b z) : Prop :=
  ∀ K, CompleteSource D.g D.field D.slab K →
    ∃ R A, Green c D.g D.field D.slab K R true ∧ Green c D.g D.field D.slab K A false ∧
      stripCarrier D.slab R ∧ stripCarrier D.slab A ∧
      ∀ v : Label, sourcePair D.g K (faceWardVariation D v) =
        fullCanonicalForm
          (fun y => boundaryLegendreDirection c D.g D.field (faceWardVariation D v) (0,y))
          (fun y => boundaryLegendreDirection c D.g D.field (A-R) (0,y))

/-- No condition on the location of the compact source relative to the
equator and no gauge correction to the tested label variation. -/
theorem wardAtEquator_of_strip (G : EinsteinFlow c) (hLift : e.lift = G.base.lift)
    (hRadius : e.radius ≤ G.base.radius) {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M)
    (D : Canonical.Null.Diamond e b z) (hτ : 0 < τ) (hSlab : D.slab = Ioo (-τ) τ)
    (hd : Canonical.Regular e (stripHistory z τ)) {δ : ℝ}
    (hδ : δ ∈ Ioc 0 e.small) (htime : τ ≤ e.time/δ)
    (hsize : xNorm 6 (energyData c z) < δ) : WardAtEquator D := by
  intro K hK
  obtain ⟨R,A,hR,hA,hRC,hAC⟩ := strip_signed_green hGreen D hτ hSlab hd hK
  refine ⟨R,A,hR,hA,hRC,hAC,fun v => ?_⟩
  obtain ⟨hW,heq⟩ :=
    wardVariation_homogeneous D G.base hLift hRadius hSlab hδ htime hsize v
  exact strip_legendre hτ hSlab hd hK hR hA hRC hAC _ hW heq

/-- Keep the angular and chronological data when selecting the Green
solutions. The reference and every positive member use the same slab. -/
theorem prescribed_ward_boxes (hχ : Completion χ) (G : EinsteinFlow c)
    (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    (hSize : e.small ≤ G.size) (hRadius : e.radius ≤ G.base.radius)
    {M : ℝ} (hGreen : QG.Scalar.Integration.SignedGreen G e M) (hτ : 0 < τ) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ᶠ r in 𝓝[>] (0 : ℝ),
        ∃ B : SeedBox e hχ b τ (Real.pi*c.G*η^2,a), B.r = r ∧
          WardAtEquator (B.D (0,a)) ∧
          ∀ θ ∈ closedBall (Real.pi*c.G*η^2,a) r, WardAtEquator (B.D θ) := by
  filter_upwards [self_mem_nhdsWithin,prescribed_seed_boxes hχ G hFlow hLift hSize hτ]
    with a ha hBox
  obtain ⟨δ,hδ,ht,hQ⟩ := eventually_stripHistory e χ a hτ
  have hBall := eventually_prescribed_closedBall c (show 0 < a from ha)
    (hQ.filter_mono nhdsWithin_le_nhds)
  filter_upwards [hBox] with b hb
  filter_upwards [hb,hBall] with η hη hB
  obtain ⟨R,hR,_,_,h⟩ := hB
  filter_upwards [Ioo_mem_nhdsGT hR,hη] with r hr hrB
  obtain ⟨B,rfl⟩ := hrB
  have ward (θ : Param) (hθ : θ ∈ B.V)
      (hReady : let y := PilotGrazingAmbient.seedLabel c χ θ
        Canonical.Regular e (stripHistory y τ) ∧ xNorm 6 (energyData c y) < δ) :
      WardAtEquator (B.D θ) := by
    rw [← B.label θ hθ] at hReady
    exact wardAtEquator_of_strip G hLift hRadius hGreen _ hτ (B.slab θ)
      hReady.1 hδ ht hReady.2
  exact ⟨B,rfl,ward _ B.reference hQ.self_of_nhds,
    fun θ hθ => ward θ (B.covers hθ) (h θ (closedBall_subset_closedBall hr.2.le hθ))⟩

end QG.Scalar.Measurements.Stations
