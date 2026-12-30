import QG.Scalar.Measurements.Stations.Ward.StationWardForward
import QG.Scalar.Measurements.Stations.Ward.StationWardTestExtend

/-! Forward Ward tests with equatorial data supported on an inner cut. -/

noncomputable section

open Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ContDiff

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

open private angularSliceDeriv from QG.Scalar.Measurements.Area.Multipoles.EvenQuadrupoleAngularJet

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}

open private offAxis from QG.Scalar.Measurements.Stations.Ward.StationWardForward
open private stationCutIndex_injective from QG.Scalar.Measurements.Stations.Rays.StationCutProduct
open private polarOrder from QG.Scalar.Measurements.Stations.Rays.StationCutProjections

theorem StationRankBox.wardSupported (R : StationRankBox D B)
    (hθ : θ ∈ closedBall p B.r)
    (C : StationRankCone D B θ (fun q => R.u (θ,q)) (fun q => R.v (θ,q)) H)
    {d : ℝ} (hd : 0 < d) (hdb : d ≤ b)
    {S : Finset ModeIndex} {P : Finset StationPolarIndex}
    (ho : ∀ j ∈ S, j.type = .odd ∨ j.degree < 2)
    {z : StationCutList d S P} (hz : StationCauchyTest true z) :
    ∃ W : Profile, ∃ T : StationCapField C W,
      ‖T.cut S P‖^2 ≤ 5 * ‖z‖^2 ∧
      (∀ q r : StationCutSlot S P → ℝ → ℝ, (∀ i, StationCutRegular b (q i) (r i)) →
        (stationCauchyCut b true q r).form (T.cut S P) = (stationCauchyCut d true q r).form z) ∧
      (∀ j ∈ S, ∀ x ∈ Ioo d b, T.scalar j (0,x) = 0 ∧ angularSliceDeriv (T.scalar j) (0,x) = 0) ∧
      (∀ m ∈ P, ∀ x ∈ Ioo d b, T.polar m (0,x) = 0 ∧ fderiv ℝ (T.polar m) (0,x) (1,0) = 0) := by
  obtain ⟨f, π, hCompact, hRep⟩ := stationCauchyRepresentative hz
  obtain ⟨hOuter, hBound, hForm⟩ := stationWardTestExtend hd hdb hCompact
  have hIndex := stationCutIndex_injective (P := P) ho
  let F : Profile := Function.extend stationCutIndex f 0
  let mom : Profile := Function.extend stationCutIndex π 0
  have hF (i : StationCutSlot S P) : F (stationCutIndex i) = f i := hIndex.extend_apply f 0 i
  have hMom (i : StationCutSlot S P) : mom (stationCutIndex i) = π i :=
    hIndex.extend_apply π 0 i
  have hZero (i : StationCutSlot S P) (r : ℝ) (hr : d ≤ r) :
      F (stationCutIndex i) r = 0 ∧ mom (stationCutIndex i) r = 0 := by
    obtain ⟨_, _, _, _, hfSupp, hπSupp⟩ := hCompact i
    rw [hF, hMom]
    exact ⟨image_eq_zero_of_notMem_tsupport (fun h => (hfSupp h).2.not_ge hr),
      image_eq_zero_of_notMem_tsupport (fun h => (hπSupp h).2.not_ge hr)⟩
  have hSmooth : StationSmoothCut F mom := by
    intro j
    by_cases hj : ∃ i : StationCutSlot S P, stationCutIndex i = j
    · obtain ⟨i, rfl⟩ := hj
      obtain ⟨hf, hπ, _, _, hfSupp, hπSupp⟩ := hOuter i
      rw [hF, hMom]
      exact ⟨hf, hπ, offAxis hfSupp hπSupp⟩
    · have hF₀ : F j = 0 := Function.extend_apply' f (0 : Profile) j hj
      have hMom₀ : mom j = 0 := Function.extend_apply' π (0 : Profile) j hj
      rw [hF₀, hMom₀]
      exact ⟨contDiff_const, contDiff_const, 1, zero_lt_one, fun _ _ => ⟨rfl, rfl⟩⟩
  obtain ⟨W, T, hOrdinary, hPolar⟩ := R.forward hθ C hSmooth
  have hCut : T.cut S P = stationCauchyCut b true f π := calc
    _ = stationCutData b true S P F mom := by
      apply PiLp.ext
      rintro (j | ⟨m, i⟩)
      · have hj := ho j.val j.property
        exact stationCutMode_congr C.P.radius_pos (order true j.val)
          ((T.ordinary j.val hj).1.equator C.P.radius_pos) (hSmooth.regular b j.val)
          (fun r hr => hOrdinary j.val hj r (Ioo_subset_Ioc_self hr))
      · simp only [stationCutData, PiLp.toLp_apply, stationCutIndex, Sum.elim_inr, polarOrder]
        exact stationCutMode_congr C.P.radius_pos m.val.1.val (R.polarEquator hθ C T m.val i)
          (hSmooth.regular b (seedMasterHighPair m.val.1.property m.val.2 i))
          (fun r hr => hPolar m.val i r (Ioo_subset_Ioc_self hr))
    _ = _ := by
      apply PiLp.ext
      intro i
      simp only [stationCutData, stationCauchyCut, PiLp.toLp_apply, hF, hMom]
  refine ⟨W, T, ?_, ?_, ?_, ?_⟩
  · rw [hCut, ← hRep]
    exact hBound
  · rw [hCut, ← hRep]
    exact hForm
  · intro j hj r hr
    have hData := hOrdinary j (ho j hj) r ⟨hd.trans hr.1, hr.2.le⟩
    have hVan := hZero (Sum.inl ⟨j, hj⟩) r hr.1.le
    refine ⟨hData.1.trans hVan.1, ?_⟩
    simpa only [stationWaveTime, iteratedDeriv_one, angularSliceDeriv] using hData.2.trans hVan.2
  · intro m hm r hr
    have hData (i : Fin 2) := hPolar m i r ⟨hd.trans hr.1, hr.2.le⟩
    have hVan (i : Fin 2) := hZero (Sum.inr (⟨m, hm⟩, i)) r hr.1.le
    have hPos : T.polar m (0,r) = 0 := funext fun i => (hData i).1.trans (hVan i).1
    have hMomentum : T.polarMomentum m r = 0 := funext fun i => (hData i).2.trans (hVan i).2
    refine ⟨hPos, ?_⟩
    simpa only [StationCapField.polarMomentum, facePolarMomentum, hPos, Matrix.mulVec_zero,
      sub_zero] using hMomentum

end QG.Scalar.Measurements.Stations
