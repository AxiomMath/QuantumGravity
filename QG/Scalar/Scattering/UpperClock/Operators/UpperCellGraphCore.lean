import QG.Scalar.Scattering.UpperClock.Operators.UpperCellFlow

/-! The finite-occupation energy core determines the exact upper cell group. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Canonical.UpperClock
open ScalarModel Recognition RadialDelay LogMass RadialGroup Spectral QG.Scalar.Scattering

open private upperCellSandwich_selfAdjoint upperCellInput upperCellInputCore upperCellRadialInputCore upperCellBaseCut_eq
  upperCellBaseValue upperCellBaseValue_count upperCellBaseCountAction from QG.Scalar.Scattering.UpperClock.Operators.UpperCellSandwich
open private upperCellBaseGroup upperCellBaseGroup_derivative upperCellBoundedOrdinary from QG.Scalar.Scattering.UpperClock.Operators.UpperCellFlow
open private lowerClock_installedBounds from QG.Scalar.Scattering.LowerClock.LowerClockTotalFlow

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : Cutoff} {width : ℕ → Option ℝ}
variable {d : Design c M} {V : CellReserve.Data x M ϑ} {X : Op x.H}
variable {p : Packets x} {A : CollisionData}

private def upperCellBaseCore (L : OneStepCollisionLift x) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (j : ℕ) :
    collisionCoreSubmodule x →ₗ[ℂ] collisionCoreSubmodule x := by
  let D := upperCellInput (d := d) (V := V) F j
  let B := cellRadial (M := M) T j
  let b : collisionCoreSubmodule x →ₗ[ℂ] collisionCoreSubmodule x :=
    (D.toLinearMap.comp (collisionCoreSubmodule x).subtype).codRestrict _
      (fun u => (upperCellInputCore F hc j u).property)
  let r : collisionCoreSubmodule x →ₗ[ℂ] collisionCoreSubmodule x :=
    ((B * D).toLinearMap.comp (collisionCoreSubmodule x).subtype).codRestrict _
      (fun u => (upperCellRadialInputCore F hc T j u).property)
  let L₀ := (Complex.I/4) • D.adjoint.toLinearMap.comp
    (B.toLinearMap.comp (L.operator.comp b) + L.operator.comp r)
  refine L₀.codRestrict _ fun u => ?_
  obtain ⟨n, _, _, hcnt⟩ := u.property
  refine ⟨n+1, c.mass * M.edge (j+1), ?_, upperCellBaseValue_count L F hc T j u hcnt⟩
  let P := cellProjection x M j
  have hD : D * P = D := by
    change compress d V F j * P * P = compress d V F j * P
    rw [mul_assoc, cellProjection_idempotent]
  have hR : P * D.adjoint = D.adjoint := by
    have he := congrArg star hD
    rwa [star_mul, (cellProjection_selfAdjoint x M j).star_eq] at he
  have hPD (w : x.H.E) : P (D.adjoint w) = D.adjoint w := DFunLike.congr_fun hR w
  have hPL : P (L₀ u) = L₀ u := by
    dsimp only [L₀, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.add_apply]
    rw [map_smul]; exact congrArg ((Complex.I / 4) • ·) (hPD _)
  rw [← hPL]
  exact cellProjection_boundedEnergy x M j _

private def upperCellBasePartial (L : OneStepCollisionLift x) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (j : ℕ) : PartialOp x.H :=
  LinearPMap.mk (collisionCoreSubmodule x)
    ((collisionCoreSubmodule x).subtype.comp (upperCellBaseCore L F hc T j))

private theorem upperCellBasePartial_selfAdjoint (L : OneStepCollisionLift x) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (j : ℕ) :
    IsSelfAdjoint (upperCellBasePartial L F hc T j).closure := by
  let K := upperCellBaseCore L F hc T j
  let G := upperCellBaseCountAction L F hc T (carrier_star_eq_neg T) j
  have he (u : collisionCoreSubmodule x) {n N : ℕ} (hn : finiteCount x n u) (hN : n+1 ≤ N) :
      G.compression N u = (K u : x.H.E) :=
    upperCellBaseCut_eq L F hc T j hN u hn
  have hsym (u v : collisionCoreSubmodule x) :
      ⟪(K u : x.H.E), (v : x.H.E)⟫_ℂ = ⟪(u : x.H.E), (K v : x.H.E)⟫_ℂ := by
    obtain ⟨n, _, _, hn⟩ := u.property
    obtain ⟨m, _, _, hm⟩ := v.property
    let N := max n m + 1
    rw [← he u hn (Nat.succ_le_succ (le_max_left n m)),
      ← he v hm (Nat.succ_le_succ (le_max_right n m))]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (G.selfAdjoint N)) u v
  change IsSelfAdjoint (LinearPMap.mk (collisionCoreSubmodule x)
    ((collisionCoreSubmodule x).subtype.comp K)).closure
  apply isSelfAdjoint_closure_of_analytic_core K (dense_collisionCore x) hsym
    (one_div_pos.mpr (show 0 < 2 * G.C from mul_pos (by norm_num) G.C_pos))
  intro u z hz
  obtain ⟨n, _, _, hn⟩ := u.property
  refine summable_count_filtered_core K (fun n u => finiteCount x n u)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) G.C_pos.le) ?_ hn z
    ((lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) G.C_pos)).mp hz)
  intro n u hu
  refine ⟨upperCellBaseValue_count L F hc T j u hu, ?_⟩
  change ‖(K u : x.H.E)‖ ≤ _
  rw [← he u hu (le_rfl : n+1 ≤ n+1)]
  apply ((G.compression (n+1)).le_opNorm _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (G.norm_le (n+1)).trans
  push_cast
  nlinarith [G.C_pos.le, mul_nonneg (Nat.cast_nonneg n) G.C_pos.le]

private theorem upperCellGraphCore_of_closure (L : OneStepCollisionLift x) (F : CellFrame.Data x M X)
    (hc : CompressionCount d V F) (T : Carrier x ϑ width) (j : ℕ) :
    IsGraphCore (upperCellBasePartial L F hc T j).closure (collisionCore x) := by
  let P := upperCellBasePartial L F hc T j
  have hP := upperCellBasePartial_selfAdjoint L F hc T j
  have hc : P.IsClosable := hP.isClosed.isClosable.leIsClosable P.le_closure
  have he : {q : x.H.E × x.H.E | q.1 ∈ collisionCore x ∧ Graph P.closure q.1 q.2} =
      (P.graph : Set _) := by
    ext ⟨u,v⟩
    constructor
    · rintro ⟨hu, hv⟩
      let u' : P.domain := ⟨u, hu⟩
      have hg := graphMem.mpr (LinearPMap.le_graph_of_le P.le_closure (P.mem_graph u'))
      exact graphMem.mp ⟨u'.property, QG.Spectral.graphUnique hg hv⟩
    · intro hv
      exact ⟨(graphMem.mpr hv).choose, graphMem.mpr (LinearPMap.le_graph_of_le P.le_closure hv)⟩
  intro u v
  change Graph P.closure u v ↔ (u,v) ∈ closure _
  rw [he, graphMem, ← hc.graph_closure_eq_closure_graph]
  rfl

/-- The full signed upper cell group has the physical collision core as a
Stone graph core, including the effect of all ordinary degrees. -/
theorem upperFullCellGroup_graphCore (h : FullCollisionCoreBounds p A)
    {V : CellReserve.Data h.fullSignedRealization M ϑ} {X : Op h.fullSignedRealization.H}
    (F : CellFrame.Data h.fullSignedRealization M X) (hc : CompressionCount d V F)
    (T : Carrier h.fullSignedRealization ϑ width) (j : ℕ) :
    ∃ S : Spectrum h.fullSignedRealization.H, Stone S (upperFullCellGroup h F hc T j).U ∧
      IsGraphCore S.operator (collisionCore h.fullSignedRealization) := by
  let H := lowerClock_installedBounds h
  let L := H.baseOneStepLift
  let G := upperCellBaseGroup L F hc T (carrier_star_eq_neg T) j
  let P := upperCellBasePartial L F hc T j
  let B := upperCellBoundedOrdinary (d := d) (V := V) H F T j
  have hB : IsSelfAdjoint B := by
    unfold B upperCellBoundedOrdinary
    exact upperCellSandwich_selfAdjoint (cellRadial_skew T j (carrier_star_eq_neg T))
      (H.ordinaryBandOperator_selfAdjoint _)
  obtain ⟨S₀, hS₀, hP⟩ := G.exists_spectrum_eq_closure P
    (upperCellBasePartial_selfAdjoint L F hc T j) (upperCellBaseGroup_derivative L F hc T (carrier_star_eq_neg T) j)
  obtain ⟨S, hS, hgraph⟩ := G.exists_perturbedSpectrum hS₀ hB
  have he : S.operator = addBoundedCollision S₀.operator B := by
    apply LinearPMap.eq_of_eq_graph
    ext ⟨u,y⟩
    rw [← graphMem, ← graphMem, hgraph, addBoundedCollision_graph]
  refine ⟨S, hS, ?_⟩
  rw [he, hP]
  exact addBoundedCollision_graphCore B (upperCellGraphCore_of_closure L F hc T j)

end QG.Canonical.UpperClock
