import QG.Scalar.Measurements.Stations.Rays.StationCutProjections
import QG.Scalar.Measurements.Stations.Rays.StationCutConservation
import QG.Scalar.Measurements.Stations.Rays.StationCutGraph

/-! The canonical equal-trace map on the two completed real Cauchy spaces. -/

noncomputable section

open Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

namespace StationRankBox

variable (R : StationRankBox D B) (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)

/-- A single bounded real equivalence before prescribing the test. It keeps every
rim value and the full canonical form, including pairs with nonzero rims. -/
theorem cutTransport (hθ : θ ∈ closedBall p B.r) (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)
    {K : ℝ} (hK : 1 ≤ K) (h : C.CanonicalBound K) :
    ∃ T : stationCutProduct C.cone.length false S P ≃L[ℝ]
        stationCutProduct C.P.radius_pos true S P,
      (∀ z, ‖T z‖^2 ≤ 45*K * ‖z‖^2) ∧
      (∀ w, ‖T.symm w‖^2 ≤ 45*K * ‖w‖^2) ∧
      (∀ z w, (T z).val.form (T w).val = z.val.form w.val) ∧
      (∀ z i, stationCutRim b ((T z).val i) =
        stationCutRim (C.P.realize hχ C.hz).B (z.val i)) ∧
      ∀ {G : Profile} (Y : StationMatchedCap C G),
        (T ⟨Y.flat.cut S P,Y.flat.cut_mem C.cone.length S P⟩).val = Y.curved.cut S P := by
  let A := R.cutPairs hθ C S P ho
  obtain ⟨T,hGraph,hF,hB⟩ := stationCutGraph A (stationCutProduct C.cone.length false S P)
    (stationCutProduct C.P.radius_pos true S P) (stationCutProduct_closed ..)
    (stationCutProduct_closed ..) (R.cutPairs_fst hθ C S P ho) (R.cutPairs_snd hθ C S P ho hK h)
    (show 1 ≤ 45*K by linarith only [hK]) (R.cutPairs_bound hθ C S P ho hK h)
  have hT (z : stationCutProduct C.cone.length false S P) :
      (z.val,(T z).val) ∈ closure (A : Set (StationCutList (C.P.realize hχ C.hz).B S P ×
        StationCutList b S P)) := (hGraph z (T z)).mp rfl
  refine ⟨T,hF,hB,?_,?_,?_⟩
  · exact fun z w => stationCut_form_closure (R.cutPairs_form hθ C S P ho) _ (hT z) _ (hT w)
  · exact fun z => stationCut_rim_closure (R.cutPairs_rim hθ C S P ho) _ (hT z)
  · intro G Y
    have hZ := R.cut_mem hθ C S P ho Y.curved
    exact congrArg Subtype.val ((hGraph ⟨_,Y.flat.cut_mem C.cone.length S P⟩ ⟨_,hZ⟩).mpr
      (subset_closure ⟨G,Y,rfl⟩))

end StationRankBox
end QG.Scalar.Measurements.Stations
