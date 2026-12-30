import QG.Scalar.Scattering.Transport.FieldPolygonFibre
import QG.Scalar.Scattering.Transport.FieldPolygonCover
import QG.Scalar.Scattering.Transport.FieldAffineWeight
import QG.Scalar.Scattering.Transport.FieldCutSequence
import QG.Scalar.Scattering.Transport.FieldCutSpan

/-! The entire closed span of polygon copies at one physical setting
passes the cut tests. No estimate depends on the copy depth. -/

noncomputable section

open Set Filter MeasureTheory
namespace QG.Scalar.Scattering
open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical.PolygonView
open QG.Scalar.Microscopic.PhysicalPolygonEmbedding QG.Scalar.Microscopic.PhysicalPolygonRead

variable {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order}
    {A : Canonical.PolygonView.Chart s μ shape} {c : Constants} {x : Realized c}
    {b : Radius} {price : Body.Calibration b} {p : Packed s} {initial : ℕ}
    {t C : ℝ} {d : Mesh s} {M : Shapes A p} {IZ : Iso x.H x.H}
    (D : Canonical.EmissionSpace.Copies price initial t C d M IZ)

theorem fieldPolygonOccupied {u : x.H.E}
    (hu : u ∈ closure (Submodule.span ℂ (fieldPolygonGenerators D) : Set x.H.E)) :
    Canonical.BodyPlacement.Supported x u (fun _ q σ => Occupied A c q σ) := by
  intro k
  refine ae_all_iff.mpr fun σ => fieldCut_span_support (x := x) σ _ ?_ hu
  intro w hw
  obtain ⟨_,_,_,_,_,_,h⟩ := mem_iUnion.mp hw
  exact (h.1 k).mono fun _ hq => hq σ

set_option maxHeartbeats 750000 in
theorem FieldCutSequence.of_polygon [SigmaFinite μ]
    (hJ : ∀ odd, AEMeasurable (jacobianWeight A) ((rows μ odd).restrict (A.domain odd)))
    (hPole : ∀ odd j, AEMeasurable (fun a : Row => A.pole a.shape j)
      ((rows μ odd).restrict (A.domain odd)))
    {v : ℕ → x.H.E} (hb : ∃ C : ℝ, ∀ j, ‖v j‖ ≤ C)
    (hv : ∀ j, v j ∈ closure (Submodule.span ℂ (fieldPolygonGenerators D) : Set x.H.E)) :
    FieldCutSequence x v := by
  intro g
  refine FieldCutTest.of_polygon_cover A x v hb (fun j => fieldPolygonOccupied D (hv j)) ?_
  intro odd n σ τ
  let S := insertSpins odd τ σ
  have hD := orderedImage_measurable A c odd n
  have hμ := fieldPolygonMap_class A c odd n (hJ odd)
  refine FieldCutTest.of_chart (fieldPolygonMeasure μ odd n) _
    (fieldPolygonMap_measurable A c odd n) _ (fieldPolygonDomain_measurable A odd n)
    c (fieldPolygonBlock odd n) (by simp) (fieldPolygonRadialChart A c odd n)
    _ hD hμ.1 hμ.2 _
    (fun j => ((x.F.valid _ (v j)).1 S).indicator hD.nullMeasurableSet)
    (fieldCut_bound_indicator hb S hD) (fun _ => ae_of_all _ fun _ h => indicator_of_notMem h _)
    ?_
  filter_upwards [ae_all_iff.mpr fun j =>
    fieldPolygonFibre_mem D odd n (hJ odd) (hPole odd) σ τ (hv j)] with z hz
  refine ⟨fieldPolygonFibre D odd n τ z,inferInstance,fun j => ?_⟩
  obtain ⟨b,hb,hb'⟩ := hz j
  refine ⟨b,hb,?_⟩
  filter_upwards [hb'] with ζ hζ hΩ
  rw [indicator_of_mem (fieldPolygonMap_mem A c odd hΩ)]
  exact hζ hΩ

end QG.Scalar.Scattering
