import QG.Scalar.Integration.Shapes.RegisteredShapeRawMomentum
import QG.Scalar.Integration.Shapes.RegisteredShapeSignal

/-! Closed subspace membership through the original polygon coefficient. -/

noncomputable section

open Filter MeasureTheory
open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (RecoilTransform polygonMeasure)
open scoped Classical

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid

open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (recoil_commute_compLp)
open private guardedKey_fixed from QG.Scalar.Integration.Shapes.RegisteredShapeRawMomentum
open private shapeMeasure from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap
open private regroup_frame from QG.Scalar.Integration.Shapes.RegisteredShapeSignal

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096

variable {c : Constants} (x : Realized c) {μ : Measure Mat3} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem frameFourier_fixed (T : RecoilTransform x.H) (L : Op x.H) (U : Signal x μ)
    (h : ∀ᵐ q ∂μ.prod (volume : Measure Four), L (U q) = U q) :
    ∀ᵐ q ∂μ.prod (volume : Measure Four),
      L (frameFourier x μ T U q) = frameFourier x μ T U q := by
  borelize x.H.E
  let V := frameFourier x μ T U
  have hV : Measurable (⇑V : Mat3 × Four → x.H.E) := (Lp.stronglyMeasurable V).measurable
  have hMeas : MeasurableSet {q | L (V q) = V q} :=
    measurableSet_eq_fun (L.continuous.measurable.comp hV) hV
  apply (Measure.ae_prod_iff_ae_ae hMeas).mpr
  filter_upwards [Measure.ae_ae_of_ae_prod h, frameFourier_section x μ T U] with g hg hSection
  obtain ⟨v, hv, hFourier⟩ := hSection
  have hInput : L.compLp v = v := by
    apply Lp.ext
    filter_upwards [hv, hg, L.coeFn_compLp v] with q hq hin hmap
    change L.compLp v q = L (v q) at hmap
    rw [hmap, hq, hin]
  have hOutput : L.compLp (T.fourier v) = T.fourier v := by
    rw [← recoil_commute_compLp, hInput]
  filter_upwards [hFourier, L.coeFn_compLp (T.fourier v)] with q hq hmap
  change L.compLp (T.fourier v) q = L (T.fourier v q) at hmap
  change L (frameFourier x μ T U (g,q)) = frameFourier x μ T U (g,q)
  rw [hq, ← hmap, hOutput]

private theorem signedRecoil_fixed {s : QG.ScalarModel.BH.IdleLaw.Setting}
    (p : Packed s) (keys : ∀ j, MemLp (p.key j) 2 volume) (L : Op x.H)
    (R : PartnerFrame.Signs → Signal x μ)
    (h : ∀ a, ∀ᵐ q ∂μ.prod (volume : Measure Four), L (R a q) = R a q)
    (e : PartnerFrame.Signs) (j : Fin p.n) :
    ∀ᵐ q ∂μ.prod (volume : Measure Space3),
      L (signedRecoil x p keys R e j q) = signedRecoil x p keys R e j q := by
  have hKeys (b : Bool) := guardedKey_fixed x (s := s) (fun _ => L)
    (R (e.1,b)) (h (e.1,b)) ((keys j).restrict _)
  filter_upwards [signedRecoil_ae x p keys R, ae_all_iff.mpr hKeys] with q hFormula hq
  rw [hFormula e j, map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul, hq b]

/-- The original polygon coefficient stays in any fixed closed submodule
containing the incident sections almost everywhere for each sign. -/
theorem signalCoefficient_frameFourier_mem {s : QG.ScalarModel.BH.IdleLaw.Setting}
    {shape : Shape41 → Order} {A : Chart s μ shape} {p : Packed s}
    (M : Shapes A p) (d : Mesh s) (z : QG.ScalarModel.BH.IdleLaw.Slot)
    (keys : ∀ j, MemLp (p.key j) 2 volume) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : PartnerFrame.Signs → E →L[ℂ] Signal x μ) (T : RecoilTransform x.H) (u : E)
    (K : Submodule ℂ x.H.E) (hK : IsClosed (K : Set x.H.E))
    (h : ∀ a, ∀ᵐ q ∂μ.prod (volume : Measure Four), R a u q ∈ K) :
    ∀ᵐ q ∂polygonMeasure μ,
      signalCoefficient x M d z keys (fun a => (frameFourier x μ T).comp (R a)) u q ∈ K := by
  let : CompleteSpace K := hK.completeSpace_coe
  let L := K.starProjection
  let V (a : PartnerFrame.Signs) := (frameFourier x μ T).comp (R a)
  have hFourier (a : PartnerFrame.Signs) :
      ∀ᵐ q ∂μ.prod (volume : Measure Four), L (V a u q) = V a u q :=
    frameFourier_fixed x T L (R a u)
      ((h a).mono fun _ hq => K.starProjection_eq_self_iff.mpr hq)
  have hRadial : ∀ᵐ q ∂μ.prod (volume : Measure Space3), ∀ e j,
      signedRecoil x p keys (fun a => V a u) e j q ∈ K := by
    refine ae_all_iff.mpr fun e => ae_all_iff.mpr fun j => ?_
    exact (signedRecoil_fixed x p keys L (fun a => V a u) hFourier e j).mono
      fun _ hq => K.starProjection_eq_self_iff.mp hq
  have hPolygon : ∀ᵐ q : QG.Scalar.Microscopic.PhysicalPolygonRead.Base ∂polygonMeasure μ, ∀ e j,
      signedRecoil x p keys (fun a => V a u) e j (q.1,q.2.1) ∈ K :=
    (regroup_frame μ).quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_fst (ν := shapeMeasure)).ae hRadial)
  filter_upwards [signalCoefficient_ae x M d z keys V u, hPolygon] with q hFormula hq
  change signalCoefficient x M d z keys V u q ∈ K
  rw [hFormula]
  exact K.sum_mem fun e _ => K.sum_mem fun j _ => K.smul_mem _ (hq e j)

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid
