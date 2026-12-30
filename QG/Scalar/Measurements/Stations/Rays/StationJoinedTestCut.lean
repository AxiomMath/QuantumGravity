import QG.Scalar.Measurements.Stations.Rays.StationJoinedTransport
import QG.Scalar.Measurements.Stations.Rays.StationCapSolve

/-! Compact matched tests give flat joined cuts with zero collar. -/

noncomputable section

open Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

theorem StationRankBox.testCut (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    (G : Profile) (hG : smoothList G (Ioo 0 (C.P.realize hχ C.hz).B))
    (S : Finset ModeIndex) (P : Finset StationPolarIndex) :
    ∃ Y : StationMatchedCap C G, Y.curved.zeroRim ∧
      (∀ j, G j = 0 → Y.curved.scalar j = 0 ∧ Y.flat.field j = 0) ∧
      (∀ m : StationPolarIndex, (∀ i, G (seedMasterHighPair m.1.property m.2 i) = 0) →
        Y.curved.polar m = 0) ∧
      ∃ z : StationCutJoined C.cone.length false S P,
        z.val.1.val = Y.flat.cut S P ∧ z.val.2 = 0 := by
  obtain ⟨K, hK, hIn, hSupport⟩ := hG.1
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds
    (show (0 : ℝ) ∉ K from fun h => (hIn h).1.false))
  have hOff (j : ModeIndex) (s : ℝ) (hs : s < δ) : G j s = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro h
    have hPositive := (hIn (hSupport j h)).1
    exact hBall (by simpa only [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hPositive] using hs)
      (hSupport j h)
  obtain ⟨Y, hFlat, hZero, hPolar⟩ := R.matchTests hθ C G
    (fun j => ⟨contDiff_infty.mpr (hG.2.1 j), δ, hδ, hOff j⟩)
  have hRim (j : ModeIndex) : Y.flat.field j (0,(C.P.realize hχ C.hz).B) = 0 :=
    (hFlat j).trans (image_eq_zero_of_notMem_tsupport fun h => (hIn (hSupport j h)).2.false)
  refine ⟨Y, ⟨fun j hj => (Y.ordinary j hj).trans (hRim j), ?_⟩, hZero, hPolar, ?_⟩
  · intro m
    funext i
    exact (Y.coupled m i).trans (hRim _)
  · have hCutRim (i : StationCutSlot S P) :
        stationCutRim (C.P.realize hχ C.hz).B (Y.flat.cut S P i) = 0 := by
      let j := stationCutIndex i
      have hj := (stationCutRim_apply C.cone.length j.degree
        ((Y.flat.wave j).equator C.cone.length)).trans (hRim j)
      rcases i with k | ⟨m, k⟩ <;> exact hj
    let flat : StationCutInside C.cone.length false S P :=
      ⟨Y.flat.cut S P, Y.flat.cut_mem C.cone.length S P⟩
    have hJoin : (flat, 0) ∈ stationCutCollar C.cone.length false S P := by
      apply (stationCutCollar_mem C.cone.length false _).2
      intro i
      change stationCutRim (C.P.realize hχ C.hz).B (Y.flat.cut S P i) =
        stationCutRim 1 ((0 : StationCutList 1 S P) i)
      rw [PiLp.zero_apply, map_zero]
      exact hCutRim i
    exact ⟨⟨(flat, 0), hJoin⟩, rfl, rfl⟩

end QG.Scalar.Measurements.Stations
