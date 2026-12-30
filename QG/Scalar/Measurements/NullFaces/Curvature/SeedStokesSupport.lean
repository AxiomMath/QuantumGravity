import QG.Scalar.Measurements.NullFaces.Curvature.SeedStokesCurrent
import QG.Scalar.Measurements.NullFaces.Curvature.SourceConeEquator

/-! Physical support of the original signed Green current at the equator and rim. -/

noncomputable section

open Filter MeasureTheory Metric Set QG.ScalarModel QG.Scalar.Fields QG.Scalar.Geometry
open QG.ScalarModel.Null (Completion Seed Param)
open QG.Canonical.Null (completeIn)
open QG.Scalar.Measurements.Stations (StationConeControl stationConeWait stationCone_reflect
  station_equatorial_radii)
open scoped Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- At and outside the marked coordinate sphere the advanced-minus-retarded perturbation
vanishes as a spacetime germ in both its metric and scalar components. -/
theorem SeedDiamondRawInputs.signedGreen_equator_zero_germ
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    StationConeControl D → ∀ {J R A : Source}, completeIn D J →
      Green c D.g D.field D.slab J R true → Green c D.g D.field D.slab J A false →
      ∀ y ∉ ball (0 : Space3) b, ZeroPerturbationGerm (A-R) (0,y) := by
  intro D hCone J R A hJ hR hA y hy
  have hb : b ≤ ‖y‖ := by simpa only [mem_ball,dist_zero_right,not_lt] using hy
  rcases hb.eq_or_lt with hb | hb
  · obtain ⟨U,hU,hRim,hZero,_⟩ := faceWard_seedGreenDifference_rim P hχ hz hJ hR hA
    have hp : (0,y) ∈ U := hRim ⟨rfl,hb.symm⟩
    have hNear : ∀ᶠ q in 𝓝 (0,y), q ∈ U := hU.mem_nhds hp
    exact ⟨hNear.mono fun q hq => (hZero q hq).1,hNear.mono fun q hq => (hZero q hq).2⟩
  · let p : Four := (0,y)
    have h0 : (0 : ℝ) ∈ D.slab := (stationConeWait D).time_mem
    have hP : p ∉ D.domain := by
      intro hp
      rw [D.diamond] at hp
      have h := (interior_subset hp).2
      exact hb.not_ge ((station_equatorial_radii P hχ hz).1 y h)
    have hTime : ∀ᶠ q : Four in 𝓝 p, q.1 ∈ D.slab :=
      continuous_fst.continuousAt.preimage_mem_nhds (D.regular.1.mem_nhds h0)
    obtain ⟨hReflection,_,hFlip⟩ := stationCone_reflect (D := D) hz (τ := τ) rfl rfl
    let K := locus J ∪ reflectADML '' locus J
    have hCompactJ : IsCompact (locus J) := hJ.1.1.1.union hJ.1.2.1
    have hCompact : IsCompact K := hCompactJ.union (hCompactJ.image reflectADML.continuous)
    have hSub : K ⊆ D.domain := union_subset hJ.2 ((hReflection.mono_left hJ.2).image_subset)
    have hExcludes : ∀ᶠ q in 𝓝 p, ∀ w ∈ K, ¬ Reaches D.g D.slab q w := by
      apply hCompact.eventually_forall_of_forall_eventually
      intro w hw
      have hCut : (p,w) ∉ closure (futureReachGraph (stationConeWait D)) := fun hClos =>
        hP (hCone.upper hz (τ := τ) rfl rfl h0 le_rfl
          (hCone.predecessor h0 (hSub hw) hClos))
      exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hCut)
        fun _ hq he => hq (subset_closure he)
    have hReflect : Tendsto reflectADML (𝓝 p) (𝓝 p) := by
      have hEq : reflectADML p = p := Prod.ext (by simp [p]) rfl
      have h : Tendsto reflectADML (𝓝 p) (𝓝 (reflectADML p)) := reflectADML.continuous.continuousAt
      rwa [hEq] at h
    have hA₀ : ∀ᶠ q in 𝓝 p, (A.1 q,A.2 q) = (0 : Tensor × ℝ) := by
      filter_upwards [hTime,hExcludes] with q hq hmiss
      by_contra hn
      obtain ⟨w,hw,hReach⟩ := (hA.2 q hq).2.2 hn
      exact hmiss w (Or.inl hw) hReach
    have hR₀ : ∀ᶠ q in 𝓝 p, (R.1 q,R.2 q) = (0 : Tensor × ℝ) := by
      filter_upwards [hTime,hReflect.eventually hExcludes] with q hq hmiss
      by_contra hn
      obtain ⟨w,hw,hReach⟩ := (hR.2 q hq).2.2 hn
      exact hmiss (reflectADML w) (Or.inr ⟨w,hw,rfl⟩) (hFlip hReach)
    refine ⟨(hA₀.and hR₀).mono fun q hq => ?_,(hA₀.and hR₀).mono fun q hq => ?_⟩
    · change A.1 q - R.1 q = 0
      exact sub_eq_zero.mpr (congrArg Prod.fst (hq.1.trans hq.2.symm))
    · change A.2 q - R.2 q = 0
      exact sub_eq_zero.mpr (congrArg Prod.snd (hq.1.trans hq.2.symm))

end QG.Scalar.Laboratory
