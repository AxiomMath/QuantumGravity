import QG.Scalar.Scattering.SoftLimits.Packets.HardTest
import Mathlib.Topology.MetricSpace.Thickening

/-! Compact hard neighbourhoods with a margin on pairs of nearby totals. -/

noncomputable section

open Set

namespace QG.Scalar.Scattering

open ScalarModel

/-- Compact hard shells admit compact hard neighbourhoods, with a uniform
bound on all pair squares whenever the two totals are sufficiently close. -/
theorem softHardMargins {U V : Set (Shell 2)} (hUV : Hard U V) :
    ∃ δ > (0 : ℝ), ∃ P Q : Set (Shell 2), Hard P Q ∧
      (∀ p ∈ U, ∀ x, dist x p ≤ δ → x ∈ P) ∧
      (∀ q ∈ V, ∀ y, dist y q ≤ δ → y ∈ Q) ∧
      ∀ p ∈ P, ∀ q ∈ Q, dist (total p) (total q) ≤ δ →
        ∀ B : Finset (PairIndex 2 2), B.card = 2 → δ ≤ |squareMass (signedLegs p q) B| := by
  obtain ⟨hU, hV, d, hd, hUFloor, hVFloor, hBlocks⟩ := hUV
  let e := d / 2
  have he : 0 < e := half_pos hd
  have hed : e < d := half_lt_self hd
  let L := {p : Shell 2 | (∀ i, e < ‖p i‖) ∧ e < invariantMass (total p)}
  let F := {z : Shell 2 × Shell 2 | ∀ B ∈ internal (PairIndex 2 2),
    e < |squareMass (signedLegs z.1 z.2) B|}
  let gap (z : Shell 2 × Shell 2) := dist (total z.1) (total z.2)
  let O := {z | 0 < gap z} ∪ F
  have hL : IsOpen L := by
    simp only [L, ofPred_and, ofPred_forall]
    refine (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i).norm).inter
      (isOpen_lt continuous_const ?_)
    unfold invariantMass minkowski total nullVec
    fun_prop
  have hSigned : Continuous (fun z : Shell 2 × Shell 2 => signedLegs z.1 z.2) := by
    apply continuous_pi
    rintro (i | j) <;>
      simp only [signedLegs, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, nullVec] <;> fun_prop
  have hF : IsOpen F := by
    simp only [F, ofPred_forall]
    exact isOpen_biInter_finset fun B _ =>
      isOpen_lt continuous_const ((smooth_squareMass B).continuous.comp hSigned).abs
  have hGap : Continuous gap := by
    unfold gap total nullVec
    fun_prop
  have hO : IsOpen O := (isOpen_lt continuous_const hGap).union hF
  have hUsub : U ⊆ L := fun p hp =>
    ⟨fun i => hed.trans_le ((hUFloor p hp).1 i), hed.trans_le (hUFloor p hp).2⟩
  have hVsub : V ⊆ L := fun q hq =>
    ⟨fun i => hed.trans_le ((hVFloor q hq).1 i), hed.trans_le (hVFloor q hq).2⟩
  have hUVsub : U ×ˢ V ⊆ O := by
    rintro ⟨p, q⟩ ⟨hp, hq⟩
    by_cases ht : total p = total q
    · have hzero : (∑ a, signedLegs p q a) = 0 := by
        rw [signedLegs_sum_eq, ht, sub_self]
      exact Or.inr fun B hB => hed.trans_le (hBlocks p hp q hq hzero B hB)
    · exact Or.inl (dist_pos.mpr ht)
  obtain ⟨rU, hrU, hRU⟩ := hU.exists_cthickening_subset_open hL hUsub
  obtain ⟨rV, hrV, hRV⟩ := hV.exists_cthickening_subset_open hL hVsub
  obtain ⟨rUV, hrUV, hRUV⟩ := (hU.prod hV).exists_cthickening_subset_open hO hUVsub
  let r := min rU (min rV rUV)
  have hr : 0 < r := lt_min hrU (lt_min hrV hrUV)
  let P := Metric.cthickening r U
  let Q := Metric.cthickening r V
  have hP : IsCompact P := hU.cthickening
  have hQ : IsCompact Q := hV.cthickening
  have hPL : P ⊆ L := (Metric.cthickening_mono (min_le_left _ _) U).trans hRU
  have hQL : Q ⊆ L :=
    (Metric.cthickening_mono ((min_le_right _ _).trans (min_le_left _ _)) V).trans hRV
  have hPQ : P ×ˢ Q ⊆ O := by
    have hRad : r ≤ rUV := (min_le_right _ _).trans (min_le_right _ _)
    have hSub : P ×ˢ Q ⊆ Metric.cthickening rUV (U ×ˢ V) := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      change x ∈ Metric.cthickening r U at hx
      change y ∈ Metric.cthickening r V at hy
      rw [hU.cthickening_eq_biUnion_closedBall hr.le] at hx
      rw [hV.cthickening_eq_biUnion_closedBall hr.le] at hy
      obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp hx
      obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.mp hy
      apply Metric.mem_cthickening_of_dist_le (x, y) (p, q) rUV (U ×ˢ V) ⟨hp, hq⟩
      rw [Prod.dist_eq]
      exact (max_le (Metric.mem_closedBall.mp hxp) (Metric.mem_closedBall.mp hyq)).trans hRad
    exact hSub.trans hRUV
  let K := (P ×ˢ Q) ∩ Fᶜ
  have hK : IsCompact K := (hP.prod hQ).inter_right hF.isClosed_compl
  have hSep : ∃ ε > (0 : ℝ), ∀ z ∈ K, ε < gap z := by
    by_cases hne : K.Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hGap.continuousOn
      have hpos : 0 < gap z₀ := (hPQ hz₀.1).resolve_right hz₀.2
      exact ⟨gap z₀ / 2, half_pos hpos, fun z hz => (half_lt_self hpos).trans_le (hmin hz)⟩
    · exact ⟨1, zero_lt_one, fun z hz => (hne ⟨z, hz⟩).elim⟩
  obtain ⟨ε, hε, hεK⟩ := hSep
  let δ := min r (min e ε)
  have hδ : 0 < δ := lt_min hr (lt_min he hε)
  have hδr : δ ≤ r := min_le_left _ _
  have hδe : δ ≤ e := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  have hNear (p : Shell 2) (hp : p ∈ P) (q : Shell 2) (hq : q ∈ Q)
      (h : dist (total p) (total q) ≤ δ) : (p, q) ∈ F := by
    by_contra hMiss
    exact (not_lt_of_ge (h.trans hδε)) (hεK (p, q) ⟨⟨hp, hq⟩, hMiss⟩)
  have hHard : Hard P Q := by
    refine ⟨hP, hQ, δ, hδ, ?_, ?_, ?_⟩
    · intro p hp
      exact ⟨fun i => hδe.trans ((hPL hp).1 i).le, hδe.trans (hPL hp).2.le⟩
    · intro q hq
      exact ⟨fun i => hδe.trans ((hQL hq).1 i).le, hδe.trans (hQL hq).2.le⟩
    · intro p hp q hq hzero B hB
      rw [signedLegs_sum_eq, sub_eq_zero] at hzero
      have hdist : dist (total p) (total q) ≤ δ := by rw [hzero, dist_self]; exact hδ.le
      exact hδe.trans ((hNear p hp q hq hdist) B hB).le
  refine ⟨δ, hδ, P, Q, hHard, ?_, ?_, ?_⟩
  · exact fun p hp x hx => Metric.mem_cthickening_of_dist_le x p r U hp (hx.trans hδr)
  · exact fun q hq y hy => Metric.mem_cthickening_of_dist_le y q r V hq (hy.trans hδr)
  · intro p hp q hq h B hB
    have hInternal : B ∈ internal (PairIndex 2 2) := by
      simp [internal, PairIndex, hB]
    exact hδe.trans ((hNear p hp q hq h) B hInternal).le

end QG.Scalar.Scattering
