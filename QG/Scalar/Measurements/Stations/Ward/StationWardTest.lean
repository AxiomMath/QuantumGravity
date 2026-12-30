import QG.Scalar.Measurements.Stations.Rays.StationCutRead
import QG.Scalar.Measurements.Stations.Rays.StationCapCompare
import QG.Scalar.Measurements.Stations.Rays.StationCapSum

/-! Smooth affine tests give bounded zero-rim cuts on the curved cap. -/

noncomputable section

open Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

theorem StationRankBox.wardTest (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {K : ℝ} (hK : 1 ≤ K) (bound : C.CanonicalBound K)
    (G : Profile) (s : Finset ModeIndex)
    (hG : smoothList G (Ioo 0 (C.P.realize hχ C.hz).B)) (hs : Function.support G ⊆ ↑s) :
    let h := faceEnergyDomain_smooth (positive := true) C.cone.length hG
    ∃ (S : Finset ModeIndex) (P : Finset StationPolarIndex),
      (∀ j ∈ S, j.type = .odd ∨ j.degree < 2) ∧
      ∃ Z : StationCutList b S P, Z ∈ stationCutProduct C.P.radius_pos true S P ∧
        (∀ i, stationCutRim b (Z i) = 0) ∧ ‖Z‖ ≤ Real.sqrt (5*K) * ‖faceEnergy h‖ ∧
        ∀ f X, C.CutRead f X → X.form Z = -2 * ⟪facePosition C.cone.length h,C.U f⟫_ℝ := by
  intro h
  obtain ⟨S, P, ho, _, _, hSplit⟩ := stationModePairs s
  obtain ⟨T, hRim, _, _, _, _, _⟩ := R.testCut hθ C G hG S P
  let hb := C.P.radius_pos
  refine ⟨S, P, ho, T.curved.cut S P, R.cut_mem hθ C S P ho T.curved, ?_, ?_, ?_⟩
  · rintro (j | ⟨m, i⟩)
    · have hj := ho j.val j.property
      exact (stationCutRim_apply hb (order true j.val)
        ((T.curved.ordinary j.val hj).1.equator hb)).trans (hRim.1 j.val hj)
    · exact (stationCutRim_apply hb m.val.1.val (R.polarEquator hθ C T.curved m.val i)).trans
        (congrFun (hRim.2 m.val) i)
  · have hFactor : 0 ≤ 5*K := mul_nonneg (by norm_num) (zero_le_one.trans hK)
    have hEnergy : ‖faceEnergy h‖^2 = stationCapEnergy (C.P.realize hχ C.hz).B G S P :=
      stationCapSum C.cone.length hG hs S P hSplit
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hFactor, hEnergy]
    calc
      _ ≤ 5 * T.curved.canonicalEnergy S P := (R.cut_bound hθ C T.curved S P ho).2
      _ ≤ 5 * (K * stationCapEnergy (C.P.realize hχ C.hz).B G S P) :=
        mul_le_mul_of_nonneg_left (bound T.curved S P ho).2.2.1 (by norm_num)
      _ = _ := (mul_assoc _ _ _).symm
  · intro f X hx
    obtain ⟨_, _, _, _, _, _, _, _, _, Y, hCut, hRead⟩ := hx
    rw [hCut, ← hRead G s hG hs]
    exact R.cut_reading hθ C Y T.curved s hG hs S P ho hSplit

end QG.Scalar.Measurements.Stations
