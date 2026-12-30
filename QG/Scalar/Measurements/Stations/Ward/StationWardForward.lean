import QG.Scalar.Measurements.Stations.Rays.StationCauchyForm
import QG.Scalar.Measurements.Stations.Rays.StationCutProduct
import QG.Scalar.Measurements.Stations.Rays.StationCapCauchy
import QG.Scalar.Measurements.Stations.Rays.StationCutProjections

/-! Compact equatorial cuts are realized by fields vanishing at the curved rim. -/

noncomputable section

open Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

open private stationCutIndex_injective from QG.Scalar.Measurements.Stations.Rays.StationCutProduct
open private polarOrder from QG.Scalar.Measurements.Stations.Rays.StationCutProjections

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

private theorem offAxis {f π : ℝ → ℝ}
    (hf : tsupport f ⊆ Ioo (0 : ℝ) b) (hπ : tsupport π ⊆ Ioo (0 : ℝ) b) :
    ∃ δ > (0 : ℝ), ∀ r < δ, f r = 0 ∧ π r = 0 := by
  have hIn : tsupport f ∪ tsupport π ⊆ Ioo 0 b := union_subset hf hπ
  have hClosed := (isClosed_tsupport f).union (isClosed_tsupport π)
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp (hClosed.isOpen_compl.mem_nhds
    (show (0 : ℝ) ∉ tsupport f ∪ tsupport π from fun h => (hIn h).1.false))
  refine ⟨δ, hδ, fun r hr => ?_⟩
  have hOut : r ∉ tsupport f ∪ tsupport π := by
    intro h
    have hPos := (hIn h).1
    exact hBall (by simpa only [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hPos] using hr) h
  exact ⟨image_eq_zero_of_notMem_tsupport (fun h => hOut (Or.inl h)),
    image_eq_zero_of_notMem_tsupport (fun h => hOut (Or.inr h))⟩

theorem StationRankBox.wardForward (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {S : Finset ModeIndex} {P : Finset StationPolarIndex}
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)
    {z : StationCutList b S P} (hz : StationCauchyTest true z) :
    ∃ W : Profile, ∃ Y : StationCapField C W, Y.cut S P = z ∧ Y.zeroRim := by
  obtain ⟨f, π, hCompact, hRep⟩ := stationCauchyRepresentative hz
  have hIndex := stationCutIndex_injective (P := P) ho
  let F : Profile := Function.extend stationCutIndex f 0
  let mom : Profile := Function.extend stationCutIndex π 0
  have hF (i : StationCutSlot S P) : F (stationCutIndex i) = f i := hIndex.extend_apply f 0 i
  have hMom (i : StationCutSlot S P) : mom (stationCutIndex i) = π i := hIndex.extend_apply π 0 i
  have hData (j : ModeIndex) :
      ContDiff ℝ ∞ (F j) ∧ ContDiff ℝ ∞ (mom j) ∧
        (∃ δ > (0 : ℝ), ∀ r < δ, F j r = 0 ∧ mom j r = 0) ∧ F j b = 0 := by
    by_cases hj : ∃ i : StationCutSlot S P, stationCutIndex i = j
    · obtain ⟨i, rfl⟩ := hj
      obtain ⟨hf, hπ, _, _, hfSupp, hπSupp⟩ := hCompact i
      rw [hF, hMom]
      exact ⟨hf, hπ, offAxis hfSupp hπSupp,
        image_eq_zero_of_notMem_tsupport (fun h => (hfSupp h).2.false)⟩
    · have hF₀ : F j = 0 := Function.extend_apply' f (0 : Profile) j hj
      have hMom₀ : mom j = 0 := Function.extend_apply' π (0 : Profile) j hj
      rw [hF₀, hMom₀]
      exact ⟨contDiff_const, contDiff_const, ⟨1, zero_lt_one, fun _ _ => ⟨rfl, rfl⟩⟩, rfl⟩
  have hSmooth : StationSmoothCut F mom := fun j =>
    ⟨(hData j).1, (hData j).2.1, (hData j).2.2.1⟩
  obtain ⟨W, Y, hOrdinary, hPolar⟩ := R.forward hθ C hSmooth
  have hCut : Y.cut S P = stationCutData b true S P F mom := by
    apply PiLp.ext
    rintro (j | ⟨m, i⟩)
    · have hj := ho j.val j.property
      exact stationCutMode_congr C.P.radius_pos (order true j.val)
        ((Y.ordinary j.val hj).1.equator C.P.radius_pos) (hSmooth.regular b j.val)
        (fun r hr => hOrdinary j.val hj r (Ioo_subset_Ioc_self hr))
    · simp only [stationCutData, PiLp.toLp_apply, stationCutIndex, Sum.elim_inr, polarOrder]
      exact stationCutMode_congr C.P.radius_pos m.val.1.val (R.polarEquator hθ C Y m.val i)
        (hSmooth.regular b (seedMasterHighPair m.val.1.property m.val.2 i))
        (fun r hr => hPolar m.val i r (Ioo_subset_Ioc_self hr))
  have hRep' : stationCutData b true S P F mom = z := by
    rw [← hRep]
    apply PiLp.ext
    intro i
    simp only [stationCutData, stationCauchyCut, PiLp.toLp_apply, hF, hMom]
  have hb : b ∈ Ioc (0 : ℝ) b := ⟨C.P.radius_pos, le_rfl⟩
  refine ⟨W, Y, hCut.trans hRep', ⟨fun j hj => (hOrdinary j hj b hb).1.trans (hData j).2.2.2, ?_⟩⟩
  intro m
  funext i
  exact (hPolar m i b hb).1.trans (hData (seedMasterHighPair m.1.property m.2 i)).2.2.2

end QG.Scalar.Measurements.Stations
