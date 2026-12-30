import QG.Scalar.Measurements.Stations.Ward.StationWardForward
import QG.Scalar.Measurements.Stations.Ward.StationWardEnergy
import QG.Scalar.Measurements.Stations.Ward.StationWardSkew
import QG.Scalar.Measurements.Stations.Ward.StationWardReading
import QG.Scalar.Measurements.Stations.Rays.StationCapCompare

/-! Compact zero-rim cuts give finite affine energy traces with the prescribed readings. -/

noncomputable section

open Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields
open private stationPolarMode_exists from QG.Scalar.Measurements.Stations.Ward.StationModePairs

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

theorem StationRankBox.wardCharts (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {K : ℝ} (hK : 1 ≤ K) (bound : C.CanonicalBound K)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2) :
    ∃ G : StationCutList b S P → Profile,
      (∀ z, StationCauchyTest true z → ∃ hG : energyDomain true (C.P.realize hχ C.hz).B (G z),
        ‖faceEnergy hG‖ ≤ Real.sqrt K * ‖z‖ ∧
        ∀ f X, C.CutRead f X → X.form z = -2 * ⟪facePosition C.cone.length hG,C.U f⟫_ℝ) ∧
      ∀ z, StationCauchyTest true z → ∀ v, StationCauchyTest true v →
        z.form v = -faceSigma (C.P.realize hχ C.hz).B (G z) (G v) := by
  classical
  let d := (C.P.realize hχ C.hz).B
  have hd : 0 < d := C.cone.length
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  obtain ⟨s, hSplit⟩ := stationWardSlots S P ho
  have hCharts (z : StationCutList b S P) (hz : StationCauchyTest true z) :
      ∃ (G W : Profile) (Y : StationCapField C W), Y.cut S P = z ∧
        Function.support G ⊆ ↑s ∧ (∀ j ∈ s, EqOn (G j) (W j) (Ioo 0 d)) ∧
        ∃ hG : energyDomain true d G, ‖faceEnergy hG‖ ≤ Real.sqrt K * ‖z‖ ∧
          ∀ f X, C.CutRead f X → X.form z = -2 * ⟪facePosition hd hG,C.U f⟫_ℝ := by
    obtain ⟨W, Y, hCut, hY⟩ := R.wardForward hθ C ho hz
    obtain ⟨F, hF, hTrace, hOrdinary, hPolar⟩ := Y.trace
    have hRim (j : ModeIndex) : F j d = 0 := by
      by_cases hj : j.type = .odd ∨ j.degree < 2
      · exact (hOrdinary j hj).trans (hY.1 j hj)
      · obtain ⟨hType, hDegree⟩ := not_or.mp hj
        let m : StationPolarIndex := ⟨⟨j.degree, Nat.le_of_not_gt hDegree⟩, j.component⟩
        obtain ⟨i, hi⟩ := stationPolarMode_exists j hType m.1.property
        have hIndex : seedMasterHighPair m.1.property m.2 i = j := hi
        rw [← hIndex]
        exact (hPolar m i).trans (congrFun (hY.2 m) i)
    obtain ⟨G, hSupport, hGF, hG, hEnergy⟩ :=
      stationWardEnergy hd F (fun j => ⟨(hF j).1, (hF j).2, hRim j⟩) s
    have hGW (j : ModeIndex) (hj : j ∈ s) : EqOn (G j) (W j) (Ioo 0 d) :=
      (hGF j hj).trans (hTrace j)
    refine ⟨G, W, Y, hCut, hSupport, hGW, hG, ?_, ?_⟩
    · apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt hK₀]
      calc
        ‖faceEnergy hG‖^2 = stationCapEnergy d W S P :=
          hEnergy.trans (stationWardSum hd hSplit (fun j _ => hTrace j))
        _ ≤ K * Y.canonicalEnergy S P := (bound Y S P ho).2.2.2
        _ ≤ K * ‖z‖^2 := by
          rw [← hCut]
          exact mul_le_mul_of_nonneg_left (R.cut_bound hθ C Y S P ho).1 hK₀
    · intro f X hx
      simpa only [hCut] using R.wardReading hθ C ho hSplit Y hY hG hSupport hGW hx
  choose G' W Y hCut hSupport hTrace hRead using hCharts
  let G (z : StationCutList b S P) : Profile := if hz : StationCauchyTest true z then G' z hz else 0
  have hG_eq (z : StationCutList b S P) (hz : StationCauchyTest true z) : G z = G' z hz :=
    dite_eq_left hz
  refine ⟨G, ?_, ?_⟩
  · intro z hz
    rw [hG_eq z hz]
    exact hRead z hz
  · intro z hz v hv
    calc
      z.form v = (Y z hz).form (Y v hv) S P := by
        rw [← R.cut_form hθ C (Y z hz) (Y v hv) S P ho, hCut z hz, hCut v hv]
      _ = _ := by
        rw [(Y z hz).skew (Y v hv) S P ho, hG_eq z hz, hG_eq v hv]
        exact stationWardSkew hd hSplit (hSupport v hv) (hTrace z hz) (hTrace v hv)

end QG.Scalar.Measurements.Stations
