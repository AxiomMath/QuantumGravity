import QG.Scalar.Measurements.Stations.Rays.StationCutTransport
import QG.Scalar.Measurements.Stations.Rays.StationCutCollar

/-! Extension of the equal-trace map over a common exterior collar. -/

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

/-- This equivalence acts identically on the exterior, including at the matching rim.
The two inner cuts can have different radii and different centrifugal orders. -/
theorem joinedTransport (hθ : θ ∈ closedBall p B.r) (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)
    {K : ℝ} (hK : 1 ≤ K) (h : C.CanonicalBound K) :
    ∃ L : StationCutJoined C.cone.length false S P ≃L[ℝ]
        StationCutJoined C.P.radius_pos true S P,
      (∀ z, ‖L z‖^2 ≤ 45*K * ‖z‖^2) ∧
      (∀ w, ‖L.symm w‖^2 ≤ 45*K * ‖w‖^2) ∧
      (∀ z w, stationJoinedForm (L z) (L w) = stationJoinedForm z w) ∧
      (∀ z, (L z).val.2 = z.val.2) ∧
      ∀ {G : Profile} (Y : StationMatchedCap C G) (z : StationCutJoined C.cone.length false S P),
        z.val.1.val = Y.flat.cut S P →
        (L z).val.1.val = Y.curved.cut S P := by
  obtain ⟨T,hT,hU,hForm,hRim,hMatch⟩ := R.cutTransport C S P hθ ho hK h
  obtain ⟨L,hL,hLeft,hRight,hKeep⟩ :=
    stationJoinCut (show 1 ≤ 45*K by linarith only [hK]) T hT hU hForm hRim
  refine ⟨L,hLeft,hRight,hKeep,fun z => congrArg Prod.snd (hL z),?_⟩
  intro G Y z hz
  have he : z.val.1 = ⟨Y.flat.cut S P,Y.flat.cut_mem C.cone.length S P⟩ := Subtype.ext hz
  rw [hL,he]
  exact hMatch Y

end StationRankBox
end QG.Scalar.Measurements.Stations
