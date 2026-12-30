import QG.Scalar.Measurements.Stations.Rays.StationCutFlat
import QG.Scalar.Measurements.Stations.Rays.StationCutCurved
import QG.Scalar.Measurements.Stations.Rays.StationCapClosure

/-! The equal-trace graph on finite Cartesian products of Cauchy cuts. -/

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

/-- The graph is oriented from the flat energy to the marked one. -/
def StationMatchedCap.pair {u v : QuotientPoint → ℝ} {C : StationRankCone D B θ u v H}
    {W : Profile} (Y : StationMatchedCap C W) (S : Finset ModeIndex) (P : Finset StationPolarIndex) :
    StationCutList (C.P.realize hχ C.hz).B S P × StationCutList b S P :=
  (Y.flat.cut S P, Y.curved.cut S P)

namespace StationRankBox

variable (R : StationRankBox D B) (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)

include hθ ho

theorem pair_sub {W G : Profile} (Y : StationMatchedCap C W) (T : StationMatchedCap C G) :
    (Y.diff T).pair S P = Y.pair S P - T.pair S P :=
  Prod.ext (StationFlatCap.cut_sub C.cone.length Y.flat T.flat S P)
    (R.cut_sub hθ C Y.curved T.curved S P ho)

theorem pair_scale {W : Profile} (Y : StationMatchedCap C W) (r : ℝ) :
    (Y.scale r).pair S P = r • Y.pair S P :=
  Prod.ext (StationFlatCap.cut_scale C.cone.length Y.flat S P r)
    (R.cut_scale hθ C Y.curved S P ho r)

/-- The graph contains every matched regular pair, with no restriction on the rim. -/
def cutPairs (R : StationRankBox D B) (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    (S : Finset ModeIndex) (P : Finset StationPolarIndex)
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2) :
    Submodule ℝ (StationCutList (C.P.realize hχ C.hz).B S P × StationCutList b S P) := by
  apply Submodule.ofLinearComb {z | ∃ G : Profile, ∃ Y : StationMatchedCap C G, Y.pair S P = z}
  · obtain ⟨Y,_⟩ := R.matchTests hθ C 0 (fun _ =>
      ⟨contDiff_const,1,zero_lt_one,fun _ _ => rfl⟩)
    exact ⟨Y.pair S P,0,Y,rfl⟩
  · rintro _ ⟨W,Y,rfl⟩ _ ⟨G,T,rfl⟩ r s
    refine ⟨_,(Y.scale r).diff (T.scale (-s)),?_⟩
    rw [R.pair_sub hθ C S P ho,R.pair_scale hθ C S P ho,R.pair_scale hθ C S P ho,
      neg_smul,sub_neg_eq_add]

theorem cutPairs_bound {K : ℝ} (hK : 1 ≤ K) (h : C.CanonicalBound K) :
    ∀ z ∈ R.cutPairs hθ C S P ho,
      ‖z.1‖^2 ≤ 45*K * ‖z.2‖^2 ∧ ‖z.2‖^2 ≤ 45*K * ‖z.1‖^2 := by
  rintro _ ⟨_,T,rfl⟩
  obtain ⟨_,_,hIJ,hJI⟩ := T.energy hK h S P ho
  obtain ⟨hI,hI'⟩ := R.cut_bound hθ C T.curved S P ho
  obtain ⟨hJ,hJ'⟩ := StationFlatCap.cut_bound C.cone.length T.flat S P
  have hK₀ := zero_le_one.trans hK
  constructor
  · calc
      ‖T.flat.cut S P‖^2 ≤ 5 * T.flat.energy S P := hJ'
      _ ≤ 5 * (K * ‖T.curved.cut S P‖^2) :=
        mul_le_mul_of_nonneg_left (hJI.trans (mul_le_mul_of_nonneg_left hI hK₀)) (by norm_num)
      _ ≤ 45*K * ‖T.curved.cut S P‖^2 := by rw [← mul_assoc]; gcongr; norm_num
  · calc
      ‖T.curved.cut S P‖^2 ≤ 5 * T.curved.canonicalEnergy S P := hI'
      _ ≤ 5 * (9*K * ‖T.flat.cut S P‖^2) :=
        mul_le_mul_of_nonneg_left (hIJ.trans (mul_le_mul_of_nonneg_left hJ (by positivity)))
          (by norm_num)
      _ = 45*K * ‖T.flat.cut S P‖^2 := by ring

theorem cutPairs_form :
    ∀ z ∈ R.cutPairs hθ C S P ho, ∀ w ∈ R.cutPairs hθ C S P ho,
      z.2.form w.2 = z.1.form w.1 := by
  rintro _ ⟨_,Y,rfl⟩ _ ⟨_,T,rfl⟩
  exact (R.cut_form hθ C Y.curved T.curved S P ho).trans ((Y.skew T S P ho).trans
    (StationFlatCap.cut_form C.cone.length Y.flat T.flat S P).symm)

theorem cutPairs_rim :
    ∀ z ∈ R.cutPairs hθ C S P ho, ∀ i : StationCutSlot S P,
      stationCutRim b (z.2 i) = stationCutRim (C.P.realize hχ C.hz).B (z.1 i) := by
  rintro _ ⟨_,Y,rfl⟩ (j | ⟨m,i⟩)
  · have hj := ho j.val j.property
    have h := (Y.curved.ordinary j.val hj).1.equator C.P.radius_pos
    exact (stationCutRim_apply C.P.radius_pos (order true j.val) h).trans
      ((Y.ordinary j.val hj).trans
        (stationCutRim_apply C.cone.length j.val.degree
          ((Y.flat.wave j.val).equator C.cone.length)).symm)
  · let j := seedMasterHighPair m.val.1.property m.val.2 i
    exact (stationCutRim_apply C.P.radius_pos m.val.1.val
      (R.polarEquator hθ C Y.curved m.val i)).trans ((Y.coupled m.val i).trans
        (stationCutRim_apply C.cone.length j.degree ((Y.flat.wave j).equator C.cone.length)).symm)

end StationRankBox
end QG.Scalar.Measurements.Stations
