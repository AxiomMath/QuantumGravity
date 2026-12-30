import QG.Scalar.Measurements.NullFaces.Curvature.SourceConeEquator
import QG.Scalar.Measurements.Stations.Variation.SourceZeroMove
import QG.Scalar.Integration.Charts.CurrentMarkGenerator
import QG.Scalar.Fields.Peierls.WaitPeierlsLateSlice
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! The rising switch for the sign A−R. The retarded solution is moved
by the cut-off Cartesian gauge vector. On the upper frontier the move
gives the advanced solution, including the scalar Lie derivative. -/

noncomputable section
open Filter Set Metric QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open Canonical.Null Fields QG.Scalar.Laboratory
open ScalarModel.Null (lie movePoints Seed Completion Param)
open private lie_germ from QG.Scalar.Integration.Charts.CurrentMarkGenerator

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {z : Label} {b τ : ℝ} {D : Diamond e b z} {χ : Test} {θ : Param}
  {p : Four} {J R A : Source}

private theorem station_switch_margin (hc : IsCompact (closure D.domain))
    (hrim : ∀ p ∈ frontier D.domain, p.1 = 0 → p ∈ rimSphere b)
    {U : Set Four} (ho : IsOpen U) (hU : rimSphere b ⊆ U) :
    ∃ δ > (0:ℝ), ∀ p ∈ frontier D.domain, |p.1| ≤ δ → p ∈ U := by
  have hF := hc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hK := (hF.inter_right ho.isClosed_compl).image continuous_fst
  have hn : (0 : ℝ) ∉ Prod.fst '' (frontier D.domain ∩ Uᶜ) := by
    rintro ⟨p,⟨hp,hu⟩,he⟩
    exact hu (hU (hrim p hp he))
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (hK.isClosed.isOpen_compl.mem_nhds hn)
  refine ⟨δ/2,half_pos hδ,fun p hp ht => ?_⟩
  by_contra hu
  have hm : p.1 ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact ht.trans_lt (half_lt_self hδ)
  exact h hm ⟨p,⟨hp,hu⟩,rfl⟩

private theorem station_move_germ {X Y : Four → Four} (hX : X =ᶠ[𝓝 p] Y)
    (g : Metric4) (φ : Function4) (v : Source) :
    (movePoints g φ v X).1 p = (movePoints g φ v Y).1 p ∧
      (movePoints g φ v X).2 p = (movePoints g φ v Y).2 p := by
  simp only [movePoints,Pi.add_apply,lie_germ (g := g) EventuallyEq.rfl hX,hX.eq_of_nhds,and_self]

/-- Compactness of the moved source on an actual signed seed diamond.
The two germs use the original Cartesian background on the entire
open diamond. -/
theorem station_sourceZero_of_pureGauge (h : StationConeControl D)
    (hz : Seed c χ θ z) (hI : D.slab = Ioo (-τ) τ) (hT : D.past = -D.future)
    (hc : IsCompact (closure D.domain))
    (hrim : ∀ p ∈ frontier D.domain, p.1 = 0 → p ∈ rimSphere b)
    (hJ : completeIn D J) (hR : Green c D.g D.field D.slab J R true)
    (hA : Green c D.g D.field D.slab J A false)
    (hg : pureGauge D.g D.field D.domain b (A-R)) : sourceZero D J := by
  obtain ⟨ξ,hξ,⟨U,ho,hU,hzero⟩,he⟩ := hg
  obtain ⟨δ,hδ,hwide⟩ := station_switch_margin hc hrim ho hU
  let η (q : Four) := Real.smoothTransition (q.1/δ)
  let X (q : Four) := η q • ξ q
  have hη : ContDiff ℝ ∞ η :=
    Real.smoothTransition.contDiff.comp (contDiff_fst.div_const δ)
  have hX : ContDiffOn ℝ ∞ X D.domain :=
    hη.contDiffOn.smul (contDiffOn_infty.mpr hξ)
  apply station_sourceZero_of_move hc hR hX
  intro v p hp
  obtain ⟨hminus,hplus⟩ := station_green_frontier h hz hI hT hJ hR hA hp
  rcases lt_or_ge p.1 0 with ht | ht
  · have hneg : ∀ᶠ q : Four in 𝓝 p, q.1 < 0 :=
      continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds ht)
    have hx : X =ᶠ[𝓝 p] 0 := by
      filter_upwards [hneg] with q hq
      simp [X,η,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hq.le hδ.le)]
    obtain ⟨h₁,h₂⟩ := hminus ht.le
    filter_upwards [hx.eventually_nhds,h₁,h₂] with q hq hq₁ hq₂ _
    have hv := station_move_germ hq D.g D.field R
    rw [movePoints_zero] at hv
    exact ⟨hv.1.trans hq₁,hv.2.trans hq₂⟩
  · have hx : ∀ᶠ q in 𝓝 p, q ∈ D.domain → X q = ξ q := by
      rcases le_or_gt p.1 δ with hh | hh
      · filter_upwards [ho.mem_nhds (hwide p hp ((abs_of_nonneg ht).trans_le hh))] with q hq hd
        simp only [X,show ξ q = 0 from hzero ⟨hd,hq⟩,smul_zero]
      · have hpos : ∀ᶠ q : Four in 𝓝 p, δ < q.1 :=
          continuous_fst.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hh)
        filter_upwards [hpos] with q hq _
        simp [X,η,Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr hq.le)]
    obtain ⟨h₁,h₂⟩ := hplus ht
    filter_upwards [hx.eventually_nhds,h₁,h₂] with q hq hq₁ hq₂ hd
    have hEq : X =ᶠ[𝓝 q] ξ := by
      filter_upwards [hq,(stationCone_open D).mem_nhds hd] with r hr hrd
      exact hr hrd
    obtain ⟨hv,hw⟩ := station_move_germ hEq D.g D.field R
    obtain ⟨he₁,he₂⟩ := he q hd
    simp only [Prod.fst_sub,Prod.snd_sub,Pi.sub_apply] at he₁ he₂
    refine ⟨hv.trans ?_,hw.trans ?_⟩
    · change R.1 q + lie D.g ξ q = 0
      rw [← he₁,add_comm,sub_add_cancel]
      exact hq₁
    · change R.2 q + fderiv ℝ D.field q (ξ q) = 0
      rw [← he₂,add_comm,sub_add_cancel]
      exact hq₂

/-- The geometric implication in the inverse kernel for every physical
Green pair on the original slab. -/
theorem seed_sourceZero_of_pureGauge (E : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := E.realize hχ hz
    StationConeControl D → completeIn D J → Green c D.g D.field D.slab J R true →
      Green c D.g D.field D.slab J A false →
      pureGauge D.g D.field D.domain b (A-R) → sourceZero D J := by
  intro D h
  have hI : D.slab = Ioo (-τ) τ := rfl
  have hT : D.past = -D.future := rfl
  obtain ⟨hc,hrim⟩ := station_cone_compact h hz hI hT (station_equatorial_radii E hχ hz)
  exact station_sourceZero_of_pureGauge h hz hI hT hc hrim

end QG.Scalar.Measurements.Stations
