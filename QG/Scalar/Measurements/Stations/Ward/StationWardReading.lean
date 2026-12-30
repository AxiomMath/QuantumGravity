import QG.Scalar.Measurements.Stations.Rays.StationCutRead
import QG.Scalar.Measurements.Stations.Ward.StationWardFinite

/-! The actual Ward reading against a zero-rim trace of finite affine energy. -/

noncomputable section

open Metric Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff InnerProductSpace Interval

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open Barriers (modes)
open private stationPolarMode_exists from QG.Scalar.Measurements.Stations.Ward.StationModePairs

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

theorem StationRankBox.wardReading (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {S : Finset ModeIndex} {P : Finset StationPolarIndex}
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)
    {s : Finset ModeIndex}
    (hSplit : ∀ f : ModeIndex → ℝ,
      ∑ j ∈ s, f j = (∑ j ∈ S, f j) +
        ∑ m ∈ P, ∑ i, f (seedMasterHighPair m.1.property m.2 i))
    {W G : Profile} (Y : StationCapField C W) (hy : Y.zeroRim)
    (hG : energyDomain true (C.P.realize hχ C.hz).B G) (hs : Function.support G ⊆ ↑s)
    (he : ∀ j ∈ s, EqOn (G j) (W j) (Ioo 0 (C.P.realize hχ C.hz).B))
    {f : Amp} {X : StationCutList b S P} (hx : C.CutRead f X) :
    X.form (Y.cut S P) = -2 * ⟪facePosition C.cone.length hG,C.U f⟫_ℝ := by
  let d := (C.P.realize hχ C.hz).B
  have hd : 0 < d := C.cone.length
  obtain ⟨_, _, _, _, _, _, _, _, V, Z, hCut, hRead⟩ := hx
  obtain ⟨F, hF, hTrace, _, _⟩ := Z.trace
  obtain ⟨K, hK, hTestTrace, hOrdinary, hPolar⟩ := Y.trace
  have hRim (j : ModeIndex) : K j d = 0 := by
    by_cases hj : j.type = .odd ∨ j.degree < 2
    · exact (hOrdinary j hj).trans (hy.1 j hj)
    · obtain ⟨hType, hDegree⟩ := not_or.mp hj
      let m : StationPolarIndex := ⟨⟨j.degree, Nat.le_of_not_gt hDegree⟩, j.component⟩
      obtain ⟨i, hi⟩ := stationPolarMode_exists j hType m.1.property
      have hIndex : seedMasterHighPair m.1.property m.2 i = j := hi
      rw [← hIndex]
      exact (hPolar m i).trans (congrFun (hy.2 m) i)
  have hWard := stationWardFinite C.cone.length (C.U f) (V.read modes)
    (fun j => ⟨F j, (hF j).1, hTrace j⟩) hRead hG s hs
  calc
    _ = stationCapForm d (V.read modes) W S P := by
      rw [hCut, R.cut_form hθ C Z Y S P ho, Z.skew Y S P ho]
    _ = ∑ j ∈ s, stationCapSkew d (W j) (V.read modes j) :=
      (hSplit (fun j => stationCapSkew d (W j) (V.read modes j))).symm
    _ = -2 * ∑ j ∈ s, ∫ t in (0:ℝ)..d, G j t * deriv (V.read modes j) t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [stationCapSkew_parts hd (hK j).1 (hF j).1 (hK j).2 (hRim j) (hTestTrace j) (hTrace j)]
      apply congrArg (-2 * ·)
      apply intervalIntegral.integral_congr_Ioo_of_le hd.le
      intro t ht
      change W j t * deriv (V.read modes j) t = G j t * deriv (V.read modes j) t
      rw [he j hj ht]
    _ = _ := congrArg (-2 * ·) hWard

end QG.Scalar.Measurements.Stations
