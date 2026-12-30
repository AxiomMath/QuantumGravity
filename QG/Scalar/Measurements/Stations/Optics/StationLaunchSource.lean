import QG.Scalar.Measurements.Stations.Optics.StationLaunchPair
import QG.Scalar.Measurements.Stations.Optics.StationLaunchDensity
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeGreen
import QG.Scalar.Measurements.NullFaces.Flux.SourceZeroPair
import QG.Scalar.Fields.Peierls.WaitGaugeBoundaryJets
import QG.Scalar.Fields.Peierls.WaitGaugeEulerCovariance

/-! Compact conserved metric tests for the actual signed Bondi family. -/

noncomputable section

open Filter Set Metric MeasureTheory
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null QG.Scalar.Laboratory Fields
open Canonical.Null (Diamond)
open Geometry.ADM (contDiffAt_metric_iff)
open private wardBackground_smooth from QG.Scalar.Measurements.NullFaces.Charts.FaceWardMatchedReads
open private original_symm from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private det_contDiffOn_entries from QG.Scalar.Fields.Slices.ADMWaitSupport
open private lie_isSymm from QG.Scalar.Fields.Peierls.WaitGaugeBoundaryJets
open private lie_entry_smooth from QG.Scalar.Fields.Peierls.WaitGaugeEulerCovariance

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- The locus uses only angles in the support of the chosen angular function.
Conservation and the dual test hold on the entire signed slab. -/
theorem stationLaunchSource (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationEquatorFamily D →
    ∀ {Y : Function3}, ContDiff ℝ ∞ Y →
    ∀ {f : QuotientPoint → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ D.patch →
    ∃ H : Metric4, CompleteSource D.g D.field D.slab (H,0) ∧
      locus (H,0) ⊆ stationLaunchImage D.q (tsupport f) (tsupport Y) ∧
      ∀ w : Label, sourcePair D.g (H,0) (faceWardVariation D w) =
        ∫ a, f a * stationLaunchCurl D Y (faceWardVariation D w).1 a := by
  intro D E Y hY f hf hc hs
  let U := P.U ×ˢ P.S
  let S : Set Four := Prod.fst ⁻¹' D.slab
  have hU : IsOpen U := P.open_u.prod P.open_s
  have hS : IsOpen S := D.regular.1.preimage continuous_fst
  have hSub : tsupport f ⊆ U := fun _ ha => ⟨(hs ha).1,(hs ha).2.1⟩
  have hSlab (a : QuotientPoint) (ha : a ∈ tsupport f) (n : Space3) :
      radialMap D.q a n ∈ S := P.date a (hSub ha)
  have hVol : ContDiffOn ℝ ∞ (fun p => massElement (D.g p)) S :=
    (det_contDiffOn_entries (wardBackground_smooth D)).neg.sqrt
      (fun p hp => neg_ne_zero.mpr (station_metric_det D p hp).ne)
  obtain ⟨J,hJ,hSupp,hSymm,hDensity⟩ := stationLaunchDensity D hY hf hc hs
  obtain ⟨H,hH,hLoc,hPair⟩ := stationLaunchPair (g := D.g) (q := D.q) hc (isClosed_tsupport Y)
    hU hSub P.injective (fun _ ha => P.smooth.contDiffAt (hU.mem_nhds (hSub ha)))
    (fun _ ha => P.bondiChart_bijective_derivative (hSub ha) (hs ha).2.2)
    (fun a ha => (P.fields.orientation a (hSub ha) (hs ha).2.2).1)
    (fun a ha n _ => ⟨hVol.contDiffAt (hS.mem_nhds (hSlab a ha n)),
      Real.sqrt_pos_of_pos (neg_pos.mpr (station_metric_det D _ (hSlab a ha n)))⟩) hJ hSupp hSymm
  have hRead (h : Metric4) (φ : Function4)
      (hh : ∀ p ∈ S, ContDiffAt ℝ 1 h p ∧ (h p).IsSymm) :
      sourcePair D.g (H,0) (h,φ) = ∫ a, f a * stationLaunchCurl D Y h a :=
    (hPair h (fun a ha n _ => (hh _ (hSlab a ha n)).1.continuousAt) φ).trans
      (hDensity h fun a ha n _ => hh _ (hSlab a ha n)).symm
  refine ⟨H,?_,by simpa [locus] using hLoc,?_⟩
  · have hSmooth : ContDiffOn ℝ 2 D.g S := fun p hp =>
      (contDiffAt_metric_iff.mpr fun i j =>
        ((wardBackground_smooth D i j).contDiffAt (hS.mem_nhds hp)).of_le
          (by simp)).contDiffWithinAt
    refine stationLaunchWard D.regular.1 hH ?_ hSmooth
      (fun p hp => ⟨original_symm (D := D) p hp,station_metric_det D p hp⟩) ?_
    · rintro _ ⟨p,hp,rfl⟩
      obtain ⟨a,ha,n,_,_,rfl⟩ := hLoc hp
      exact hSlab a ha n
    · intro X hX _
      have hLie (p : Four) (hp : p ∈ S) :
          ContDiffAt ℝ 1 (lie D.g X) p ∧ (lie D.g X p).IsSymm := by
        refine ⟨contDiffAt_metric_iff.mpr fun i j => ?_,lie_isSymm ?_⟩
        · exact ((lie_entry_smooth hS (wardBackground_smooth D) hX.contDiffOn i j).contDiffAt
            (hS.mem_nhds hp)).of_le (by simp)
        · filter_upwards [hS.mem_nhds hp] with q hq
          exact original_symm (D := D) q hq
      rw [hRead _ _ hLie]
      refine integral_eq_zero_of_ae (ae_of_all _ fun a => ?_)
      by_cases ha : a ∈ tsupport f
      · exact mul_eq_zero_of_right _ (stationLaunchCurl_lie P hχ hz Y hY X hX a (hs ha))
      · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport ha) _
  · intro w
    obtain ⟨hReg,hEq⟩ := E.ward w
    exact hRead _ _ fun p hp => ⟨((hReg 1).1.contDiffAt (hS.mem_nhds hp)),(hEq p hp).1⟩

end QG.Scalar.Measurements.Stations
