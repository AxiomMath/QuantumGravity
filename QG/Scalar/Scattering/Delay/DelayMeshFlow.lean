import QG.Scalar.Scattering.Delay.DelayMeshFlowGraph
import QG.Scalar.Scattering.Delay.DelayMeshCore

/-! The bounded-energy, finite-occupation collision core determines the
derivative graph of the group on the physical mesh. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Topology Classical

namespace QG.Scalar.Scattering

open ScalarModel Canonical.RadialDelay Canonical.RadialGroup

variable {c : Constants} {x : Realized c} {M : UpperMesh}

open private Piece P from QG.Scalar.Scattering.Delay.DelayMeshUnitary
open private meshProjection meshProjection_fixed meshProjection_piece meshProjection_hasSum
  from QG.Scalar.Scattering.Delay.DelayMeshFlowGraph
open private delayCorePieces from QG.Scalar.Scattering.Delay.DelayMeshCore
open private delaySinglePieceSet from QG.Scalar.Scattering.Delay.DelayPieceProjection
open private delayPna_boundedEnergy from QG.Scalar.Scattering.Delay.DelayCircleGenerator

private theorem delayPiece_core (d : Design c M) (i : Piece) (v : x.H.E) :
    P d i v ∈ collisionCore x := by
  refine ⟨i.1, delayPieceEnergyCap c d.windows i.1 i.2, delayPna_boundedEnergy x d i.1 i.2 v, ?_⟩
  apply (finiteCount_iff i.1 (P d i v)).mpr
  intro n hn
  filter_upwards [delayPna_wave x d i.1 i.2 v n] with k hk
  simpa [delaySinglePieceSet, ne_of_lt hn] using hk

private theorem meshProjection_preserves_core (d : Design c M) (v : x.H.E)
    (h : v ∈ collisionCore x) : meshProjection d v ∈ collisionCore x := by
  obtain ⟨N, D, hE, hN⟩ := h
  have hE' (i : Piece) : boundedEnergy x D (P d i v) := by
    apply (boundedEnergy_iff D (P d i v)).mpr
    intro n
    filter_upwards [delayPna_wave x d i.1 i.2 v n, (boundedEnergy_iff D v).mp hE n]
      with k hk hv hkD
    rw [hk]
    by_cases hi : k ∈ delaySinglePieceSet c d i.1 i.2 n
    · simpa only [indicator_of_mem hi] using hv hkD
    · exact indicator_of_notMem hi _
  have hN' (i : Piece) : finiteCount x N (P d i v) := by
    apply (finiteCount_iff N (P d i v)).mpr
    intro n hn
    filter_upwards [delayPna_wave x d i.1 i.2 v n, (finiteCount_iff N v).mp hN n hn]
      with k hk hv
    rw [hk]
    by_cases hi : k ∈ delaySinglePieceSet c d i.1 i.2 n
    · simpa only [indicator_of_mem hi] using hv
    · exact indicator_of_notMem hi _
  have hs := (meshProjection_hasSum d v).1.summable
  refine ⟨N, D, ?_, ?_⟩
  · change x.F.energy.P (Iic D) (∑' i, P d i v) = ∑' i, P d i v
    rw [(x.F.energy.P (Iic D)).map_tsum hs]
    exact tsum_congr hE'
  · change x.F.number.P (Iic (N : ℝ)) (∑' i, P d i v) = ∑' i, P d i v
    rw [(x.F.number.P (Iic (N : ℝ))).map_tsum hs]
    exact tsum_congr hN'

private theorem delayPiece_sum_projection (d : Design c M) (s : Finset Piece)
    (z : Piece → x.H.E) (hz : ∀ j, P d j (z j) = z j) (i : Piece) :
    P d i (∑ j ∈ s, z j) = if i ∈ s then z i else 0 := by
  rw [map_sum]
  have he (j : Piece) (hij : i ≠ j) : P d i (z j) = 0 :=
    calc
      _ = P d i (P d j (z j)) := by rw [hz]
      _ = _ := delayPna_disjoint x d hij _
  by_cases hi : i ∈ s
  · rw [ite_eq_left hi, Finset.sum_eq_single i (fun j _ hj => he j hj.symm) (fun h => (h hi).elim), hz]
  · rw [ite_eq_right hi]
    exact Finset.sum_eq_zero fun j hj => he j (fun h => hi (h.symm ▸ hj))

theorem delayMeshRun_core_deriv (d : Design c M) (X : Piece → Op x.H)
    (hX : ∀ i, X i ∈ skewAdjoint (Op x.H))
    (hP : ∀ i, P d i * X i = X i ∧ X i * P d i = X i) (v : x.H.E) {N : ℕ} {D : ℝ}
    (hN : finiteCount x N v) (hD : boundedEnergy x D v) :
    HasDerivAt (fun t => delayMeshRun d X hX hP t v)
      (∑ i ∈ delayCorePieces d N D, X i v) 0 := by
  let s := delayCorePieces d N D
  have hz (i : Piece) : P d i (X i v) = X i v := DFunLike.congr_fun (hP i).1 v
  apply (delayMeshRun_hasDerivAt_iff d X hX hP _ _).mpr
  constructor
  · rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => meshProjection_fixed d i _ (hz i)
  · intro i
    rw [delayPiece_sum_projection d s _ hz]
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi]
    · rw [ite_eq_right hi, ← DFunLike.congr_fun (hP i).2 v, mul_apply_eq_comp,
        show P d i v = 0 from delayPna_zero_outside_corePieces d v hN hD hi, map_zero]

theorem delayMeshRun_deriv_core_closure (d : Design c M) (X : Piece → Op x.H)
    (hX : ∀ i, X i ∈ skewAdjoint (Op x.H))
    (hP : ∀ i, P d i * X i = X i ∧ X i * P d i = X i) (v y : x.H.E) :
    HasDerivAt (fun t => delayMeshRun d X hX hP t v) y 0 ↔
      (v, y) ∈ closure {z : x.H.E × x.H.E | z.1 ∈ collisionCore x ∧
        HasDerivAt (fun t => delayMeshRun d X hX hP t z.1) z.2 0} := by
  let G := {z : x.H.E × x.H.E | z.1 ∈ collisionCore x ∧
    HasDerivAt (fun t => delayMeshRun d X hX hP t z.1) z.2 0}
  refine ⟨?_, fun h => closure_minimal (fun _ hz => hz.2) (delayMeshRun_derivative_closed d X hX hP) h⟩
  intro hd
  obtain ⟨hy, hxy⟩ := (delayMeshRun_hasDerivAt_iff d X hX hP v y).mp hd
  let part (s : Finset Piece) (u : x.H.E) := ∑ i ∈ s, P d i u
  have hp (s : Finset Piece) (i : Piece) (u : x.H.E) :
      P d i (part s u) = if i ∈ s then P d i u else 0 :=
    delayPiece_sum_projection d s _ (fun j => delayPna_idempotent x d j.1 j.2 u) i
  let w (s : Finset Piece) (u : x.H.E) : x.H.E × x.H.E :=
    (u - meshProjection d u + part s v, part s y)
  have hw (s : Finset Piece) : Continuous (w s) :=
    ((continuous_id.sub (meshProjection d).continuous).add continuous_const).prodMk continuous_const
  have hm (s : Finset Piece) (u : x.H.E) (hu : u ∈ collisionCore x) : w s u ∈ G := by
    have hpart : part s v ∈ collisionCoreSubmodule x :=
      Submodule.sum_mem _ fun i _ => delayPiece_core d i v
    have hu' : u - meshProjection d u ∈ collisionCoreSubmodule x :=
      Submodule.sub_mem _ hu (meshProjection_preserves_core d u hu)
    refine ⟨Submodule.add_mem _ hu' hpart, (delayMeshRun_hasDerivAt_iff d X hX hP _ _).mpr ?_⟩
    change meshProjection d (part s y) = part s y ∧
      ∀ i, P d i (part s y) = X i (u - meshProjection d u + part s v)
    constructor
    · rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => meshProjection_fixed d i _ (delayPna_idempotent x d i.1 i.2 y)
    · intro i
      rw [← DFunLike.congr_fun (hP i).2 (u - meshProjection d u + part s v),
        mul_apply_eq_comp, map_add, map_sub, meshProjection_piece, sub_self, zero_add, hp, hp]
      split
      · rw [hxy, ← mul_apply_eq_comp, DFunLike.congr_fun (hP i).2 v]
      · rw [map_zero]
  have hc (s : Finset Piece) : w s v ∈ closure G := by
    have hh : collisionCore x ⊆ w s ⁻¹' closure G := fun u hu => subset_closure (hm s u hu)
    have hv : v ∈ closure (collisionCore x) := by rw [(dense_collisionCore x).closure_eq]; trivial
    exact closure_minimal hh (isClosed_closure.preimage (hw s)) hv
  have hv := ((meshProjection_hasSum d v).1.const_add (v - meshProjection d v))
  have hlim : Tendsto (fun s => w s v) atTop (𝓝 (v,y)) := by
    have hv' : Tendsto (fun s => v - meshProjection d v + part s v) atTop (𝓝 v) := by
      change Tendsto (fun s => v - meshProjection d v + part s v) atTop
        (𝓝 (v - meshProjection d v + meshProjection d v)) at hv
      rwa [sub_add_cancel] at hv
    have hy' : Tendsto (fun s => part s y) atTop (𝓝 y) := by
      have ht := (meshProjection_hasSum d y).1
      change Tendsto (fun s => part s y) atTop (𝓝 (meshProjection d y)) at ht
      rwa [hy] at ht
    exact hv'.prodMk_nhds hy'
  exact isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall hc)

/-- The closed realized flow of the exact supported generators. -/
def delayMeshFlow (d : Design c M) (X : Piece → Op x.H)
    (hX : ∀ i, X i ∈ skewAdjoint (Op x.H))
    (hP : ∀ i, P d i * X i = X i ∧ X i * P d i = X i) : Flow x where
  run := delayMeshRun d X hX hP
  zero := delayMeshRun_zero d X hX hP
  group := delayMeshRun_group d X hX hP
  continuous := delayMeshRun_continuous d X hX hP
  core := fun v ⟨_, _, hD, hN⟩ => ⟨_, delayMeshRun_core_deriv d X hX hP v hN hD⟩
  closed := delayMeshRun_deriv_core_closure d X hX hP

end QG.Scalar.Scattering
