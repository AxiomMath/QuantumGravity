import QG.Scalar.Measurements.Stations.Optics.StationLaunchCurl
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardCompact

/-! Local Bondi displacements have the same two mixed derivatives as a global smooth Lie field. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.Scalar.Laboratory
open QG.ScalarModel.Null (Completion Seed Param QuotientPoint polarFrame radialMap lie)
open QG.Canonical.Null (Diamond tangentMix)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private compactGraph_cutoff from QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterWardCompact
open private launchPolarIntegrand launchPolarIntegrand_smooth launchMix_lie_eq
  from QG.Scalar.Measurements.Stations.Optics.StationLaunchCurl
open private seedTrace_integral_smoothAt
  from QG.Scalar.Measurements.NullFaces.MasterFields.SeedTraceAngular
open private stationProbe_mixedPartials from QG.Scalar.Measurements.NullFaces.Flux.StationProbeLeaf

set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

private theorem launchDipole_lie_congr {g : Metric4} {ξ Z : Four → Four} {p : Four}
    (h : ξ =ᶠ[𝓝 p] Z) : lie g ξ p = lie g Z p := by
  ext i j
  have hD (k : Index) :
      fderiv ℝ (fun q => at4 (ξ q) k) p = fderiv ℝ (fun q => at4 (Z q) k) p := by
    have he : (fun q => at4 (ξ q) k) =ᶠ[𝓝 p] fun q => at4 (Z q) k :=
      h.mono fun q hq => congrArg (fun y => at4 y k) hq
    exact he.fderiv_eq
  simp only [lie, Matrix.of_apply, d4, hD, h.eq_of_nhds]

/-- Local smoothness on the ray image is sufficient for the cancellation of Lie derivatives. -/
theorem stationLaunchDipole_lieDerivs (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    ∀ {ξ : Four → Four}
      (_hξ : ∀ a ∈ D.patch, ∀ n : Space3, ‖n‖ = 1 → ∀ m : ℕ,
        ContDiffAt ℝ m ξ (radialMap D.q a n))
      {Y : Function3}, ContDiff ℝ ∞ Y → ∀ a ∈ D.patch, ∃ k : ℝ,
      HasDerivAt (fun r => stationLaunchMix D Y (lie D.g ξ) (1,0) (a.1,r)) k a.2 ∧
      HasDerivAt (fun t => stationLaunchMix D Y (lie D.g ξ) (0,1) (t,a.2)) k a.1 := by
  intro D ξ hξ Y hY a ha
  let G := seedMasterRayImage P D.patch
  have hG : IsOpen G := seedMasterRayImage_open P hχ hz D.chart.1 (subset_refl _)
  have hξG (q : Four) (hq : q ∈ G) : ContDiffAt ℝ ∞ ξ q := by
    obtain ⟨p,hp,n,hn,rfl⟩ := hq
    exact contDiffAt_infty.mpr (hξ p hp n hn)
  obtain ⟨ε,hε,hεSub⟩ := Metric.mem_nhds_iff.mp (D.chart.1.mem_nhds ha)
  let B := closedBall a (ε/2)
  have hB : B ⊆ D.patch := fun p hp => hεSub
    (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hp).trans_lt (half_lt_self hε)))
  let T := B ×ˢ sphere (0 : Space3) 1
  let F (p : QuotientPoint × Space3) : Four := radialMap D.q p.1 p.2
  let K := F '' T
  have hF : ContinuousOn F T := by
    have hq : ContinuousOn (fun p : QuotientPoint × Space3 => D.q p.1) T :=
      (D.chart.2.2.1 0).1.continuousOn.comp continuous_fst.continuousOn
        (fun _ h => hB h.1)
    exact hq.fst.prodMk (hq.snd.smul continuous_snd.continuousOn)
  have hK : IsCompact K := ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).image_of_continuousOn hF
  have hKG : K ⊆ G := by
    rintro _ ⟨⟨p,n⟩,h,rfl⟩
    exact ⟨p,hB h.1,n,mem_sphere_zero_iff_norm.mp h.2,rfl⟩
  obtain ⟨β,hβ,_,hβG,hβOne⟩ := compactGraph_cutoff hG hK hKG
  let Z (q : Four) : Four := β q • ξ q
  have hZ : ContDiff ℝ ∞ Z := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hq : q ∈ G
    · exact hβ.contDiffAt.smul (hξG q hq)
    · have hOff : q ∉ tsupport Z :=
        fun h => hq (hβG (tsupport_smul_subset_left β ξ h))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hOff)
  have hLie (p : QuotientPoint) (hp : p ∈ B) (n : Angle) :
      lie D.g ξ (radialMap D.q p n.val) = lie D.g Z (radialMap D.q p n.val) := by
    have hK' : radialMap D.q p n.val ∈ K := ⟨(p,n.val),⟨hp,n.property⟩,rfl⟩
    exact launchDipole_lie_congr
      ((hβOne _ hK').mono fun _ h => by simp [Z,h])
  have hMix (p : QuotientPoint) (hp : p ∈ B) (w : QuotientPoint) :
      stationLaunchMix D Y (lie D.g ξ) w p = stationLaunchMix D Y (lie D.g Z) w p := by
    unfold stationLaunchMix
    congr 1
    apply integral_congr_ae
    exact .of_forall fun n => by simp only [tangentMix, hLie p hp n]
  let I (p : QuotientPoint) :=
    ∫ n : Angle, launchPolarIntegrand Y (P.polarLieCoordinate Z) (p,n.val) ∂solid
  have hI : ContDiffAt ℝ 2 I a :=
    seedTrace_integral_smoothAt 2 fun n =>
      launchPolarIntegrand_smooth hY
        (P.polarLieCoordinate_smooth_cut hχ hz ha 2
          (fun n => (hZ.of_le (by simp)).contDiffAt) n)
  obtain ⟨k,hr,ht⟩ := stationProbe_mixedPartials hI
  have hNear : B ∈ 𝓝 a := closedBall_mem_nhds a (half_pos hε)
  refine ⟨k,hr.congr_of_eventuallyEq ?_,ht.congr_of_eventuallyEq ?_⟩
  · have hR : ∀ᶠ r in 𝓝 a.2, (a.1,r) ∈ B :=
      (continuous_const.prodMk continuous_id).continuousAt hNear
    exact hR.mono fun r hp => (hMix (a.1,r) hp _).trans
      (launchMix_lie_eq P hχ hz hY hZ (a.1,r) (hB hp) _ (.inl rfl))
  · have hT : ∀ᶠ t in 𝓝 a.1, (t,a.2) ∈ B :=
      (continuous_id.prodMk continuous_const).continuousAt hNear
    exact hT.mono fun t hp => (hMix (t,a.2) hp _).trans
      (launchMix_lie_eq P hχ hz hY hZ (t,a.2) (hB hp) _ (.inr rfl))

end QG.Scalar.Measurements.Stations
