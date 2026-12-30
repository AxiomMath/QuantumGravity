import QG.Scalar.Scattering.LowerClock.LowerClockTotalFlow
import QG.Scalar.Scattering.Collision.Generators.CountClosure

/-! Closure on the physical core and installation of the canonical lower flow. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical Recognition Spectral LogMass RadialGroup
open Canonical.LowerClock (low_boundedEnergy totalRadial totalAction)

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {ϑ : Cutoff} {w : ℕ → Option ℝ}

open private energyCutLinear from QG.Scalar.Scattering.Collision.Generators.CollisionBandPerturbation
open private lowerClock_radialCore lowerClock_baseAction lowerClock_baseAction_count
  lowerClock_baseCompression lowerClock_baseCompression_eq lowerClock_baseCountAction
  lowerClock_baseGroup_derivative lowerClock_selfAdjoint_of_skew lowerClock_anti
  lowerClock_anti_skew lowerClock_installedBounds
  from QG.Scalar.Scattering.LowerClock.LowerClockTotalFlow

private def lowerClock_radialCoreLinear (T : Carrier x ϑ w) (B : ℝ) :
    collisionCoreSubmodule x →ₗ[ℂ] collisionCoreSubmodule x where
  toFun := lowerClock_radialCore T B
  map_add' u v := Subtype.ext (map_add (totalRadial T B) (u : x.H.E) (v : x.H.E))
  map_smul' a u := Subtype.ext (map_smul (totalRadial T B) a (u : x.H.E))

private theorem lowerClock_baseAction_energy (L : OneStepCollisionLift x) (T : Carrier x ϑ w)
    (B : ℝ) (u : collisionCoreSubmodule x) : boundedEnergy x B (lowerClock_baseAction L T B u) := by
  have h₁ : boundedEnergy x B (totalRadial T B (L.operator (energyCutCore B u))) :=
    low_boundedEnergy B _
  have hr : boundedEnergy x B (lowerClock_radialCore T B u) := low_boundedEnergy B _
  have h₂ := L.energy B _ hr
  unfold boundedEnergy at *
  rw [lowerClock_baseAction, map_smul, map_add, h₁, h₂]

private def lowerClock_baseCoreGenerator (L : OneStepCollisionLift x) (T : Carrier x ϑ w) (B : ℝ) :
    collisionCoreSubmodule x →ₗ[ℂ] collisionCoreSubmodule x := by
  let F : collisionCoreSubmodule x →ₗ[ℂ] x.H.E := (-Complex.I) • ((-(1/4 : ℂ)) •
    ((totalRadial T B).toLinearMap.comp (L.operator.comp (energyCutLinear B)) +
      L.operator.comp (lowerClock_radialCoreLinear T B)))
  refine F.codRestrict _ fun u => ?_
  obtain ⟨n, _, _, hn⟩ := u.property
  refine ⟨n+1, B, ?_, ?_⟩
  · change boundedEnergy x B ((-Complex.I) • lowerClock_baseAction L T B u)
    have he := lowerClock_baseAction_energy L T B u
    unfold boundedEnergy at *
    rw [map_smul, he]
  · change finiteCount x (n+1) ((-Complex.I) • lowerClock_baseAction L T B u)
    have hf := lowerClock_baseAction_count L T B u hn
    unfold finiteCount at *
    rw [map_smul, hf]

private def lowerClock_basePartial (L : OneStepCollisionLift x) (T : Carrier x ϑ w) (B : ℝ) :
    PartialOp x.H :=
  LinearPMap.mk (collisionCoreSubmodule x)
    ((collisionCoreSubmodule x).subtype.comp (lowerClock_baseCoreGenerator L T B))

private theorem lowerClock_baseClosure_selfAdjoint (L : OneStepCollisionLift x)
    (T : Carrier x ϑ w) (hT : star T.op = -T.op) (B : ℝ) :
    IsSelfAdjoint (lowerClock_basePartial L T B).closure := by
  let G := lowerClock_baseCoreGenerator L T B
  let X := lowerClock_baseCountAction L T hT B
  have he (u : collisionCoreSubmodule x) {n N : ℕ} (hn : finiteCount x n u) (hN : n+1 ≤ N) :
      X.compression N u = (G u : x.H.E) :=
    lowerClock_baseCompression_eq L T B u hn hN
  have hsym (u v : collisionCoreSubmodule x) :
      ⟪(G u : x.H.E), (v : x.H.E)⟫_ℂ = ⟪(u : x.H.E), (G v : x.H.E)⟫_ℂ := by
    obtain ⟨n, _, _, hn⟩ := u.property
    obtain ⟨m, _, _, hm⟩ := v.property
    let N := max n m + 1
    rw [← he u hn (Nat.succ_le_succ (le_max_left n m)),
      ← he v hm (Nat.succ_le_succ (le_max_right n m))]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (X.selfAdjoint N)) u v
  change IsSelfAdjoint (LinearPMap.mk (collisionCoreSubmodule x)
    ((collisionCoreSubmodule x).subtype.comp G)).closure
  apply isSelfAdjoint_closure_of_analytic_core G (dense_collisionCore x) hsym
    (one_div_pos.mpr (show 0 < 2 * X.C from mul_pos (by norm_num) X.C_pos))
  intro u z hz
  obtain ⟨n, _, _, hn⟩ := u.property
  refine summable_count_filtered_core G (fun n u => finiteCount x n u)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) X.C_pos.le) ?_ hn z
    ((lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) X.C_pos)).mp hz)
  intro N v hv
  refine ⟨?_, ?_⟩
  · change finiteCount x (N+1) ((-Complex.I) • lowerClock_baseAction L T B v)
    have hc := lowerClock_baseAction_count L T B v hv
    unfold finiteCount at *
    rw [map_smul, hc]
  · change ‖(G v : x.H.E)‖ ≤ _
    rw [← he v hv (le_refl (N+1))]
    apply ((X.compression (N+1)).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (X.norm_le (N+1)).trans
    push_cast
    nlinarith [X.C_pos.le, mul_nonneg (Nat.cast_nonneg N) X.C_pos.le]

private theorem lowerClock_graphCore_of_closure (L : OneStepCollisionLift x)
    (T : Carrier x ϑ w) (hT : star T.op = -T.op) (B : ℝ) :
    IsGraphCore (lowerClock_basePartial L T B).closure (collisionCore x) := by
  let P := lowerClock_basePartial L T B
  have hc : P.IsClosable :=
    (lowerClock_baseClosure_selfAdjoint L T hT B).isClosed.isClosable.leIsClosable P.le_closure
  have he : {q : x.H.E × x.H.E | q.1 ∈ collisionCore x ∧ Graph P.closure q.1 q.2} =
      (P.graph : Set _) := by
    ext ⟨u,v⟩
    constructor
    · rintro ⟨hu, hv⟩
      let u' : P.domain := ⟨u, hu⟩
      have hg := graphMem.mpr (LinearPMap.le_graph_of_le P.le_closure (P.mem_graph u'))
      have he := (graphValue hg hg.choose).symm.trans (graphValue hv hg.choose)
      exact graphMem.mp ⟨u'.property, he⟩
    · intro hv
      exact ⟨(graphMem.mpr hv).choose, graphMem.mpr (LinearPMap.le_graph_of_le P.le_closure hv)⟩
  intro u v
  change Graph P.closure u v ↔ (u,v) ∈ closure _
  rw [he, graphMem, ← hc.graph_closure_eq_closure_graph]
  rfl

private theorem lowerClock_derivative_closed {G : BoundedInteraction.Group x.H}
    {S : Spectrum x.H} (hS : Stone S G.U) (hc : IsGraphCore S.operator (collisionCore x))
    (u y : x.H.E) : HasDerivAt (fun t => G.U t u) y 0 ↔
      (u,y) ∈ closure {q : x.H.E × x.H.E | q.1 ∈ collisionCore x ∧
        HasDerivAt (fun t => G.U t q.1) q.2 0} := by
  let f (q : x.H.E × x.H.E) := (q.1, Complex.I • q.2)
  let k (q : x.H.E × x.H.E) := (q.1, (-Complex.I) • q.2)
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hk : Continuous k := by dsimp only [k]; fun_prop
  have hfk (q : x.H.E × x.H.E) : f (k q) = q := by
    simp [f, k, smul_smul, Complex.I_mul_I]
  have hkf (q : x.H.E × x.H.E) : k (f q) = q := by
    simp [f, k, smul_smul, Complex.I_mul_I]
  let M := {q : x.H.E × x.H.E | q.1 ∈ collisionCore x ∧ Graph S.operator q.1 q.2}
  let N := {q : x.H.E × x.H.E | q.1 ∈ collisionCore x ∧
    HasDerivAt (fun t => G.U t q.1) q.2 0}
  have he (q : x.H.E × x.H.E) : HasDerivAt (fun t => G.U t q.1) q.2 0 ↔
      Graph S.operator (k q).1 (k q).2 := by
    have hd := hS.2 (k q).1 (k q).2
    rw [show Complex.I • (k q).2 = q.2 from congrArg Prod.snd (hfk q)] at hd
    exact hd
  have hM : f '' M ⊆ N := by
    rintro _ ⟨q, ⟨hq, hg⟩, rfl⟩
    exact ⟨hq, (hS.2 _ _).mpr hg⟩
  have hN : k '' N ⊆ M := by
    rintro _ ⟨q, ⟨hq, hd⟩, rfl⟩
    exact ⟨hq, (he q).mp hd⟩
  rw [he (u,y), hc]
  change k (u,y) ∈ closure M ↔ (u,y) ∈ closure N
  constructor
  · intro h
    have hm := closure_mono hM (image_closure_subset_closure_image hf ⟨k (u,y), h, hfk (u,y)⟩)
    exact hm
  · intro h
    exact closure_mono hN (image_closure_subset_closure_image hk ⟨(u,y), h, rfl⟩)

namespace FullCollisionCoreBounds

variable (h : FullCollisionCoreBounds p A)

private theorem lowerClock_spliceGroup_graphCore (T : Carrier h.fullSignedRealization ϑ w)
    (hT : star T.op = -T.op) (B : ℝ) (V : Op h.fullSignedRealization.H)
    (hV : V.adjoint = -V) :
    ∃ S : Spectrum h.fullSignedRealization.H,
      Stone S (h.lowerClockSpliceGroup T hT B V hV).U ∧
      IsGraphCore S.operator (collisionCore h.fullSignedRealization) := by
  let L := (lowerClock_installedBounds h).baseOneStepLift
  let P := lowerClock_basePartial L T B
  let K₀ := h.lowerClockBaseGroup T hT B
  let J := lowerClock_anti (totalRadial T B) ((lowerClock_installedBounds h).ordinaryBandOperator B)
  let J₀ : Op h.fullSignedRealization.H := (-Complex.I) • J
  let V₀ : Op h.fullSignedRealization.H := (-Complex.I) • V
  have hJ₀ : IsSelfAdjoint J₀ := lowerClock_selfAdjoint_of_skew
    (lowerClock_anti_skew (LowerClock.totalRadial_skew T B hT)
      ((lowerClock_installedBounds h).ordinaryBandOperator_selfAdjoint B))
  have hV₀ : IsSelfAdjoint V₀ := lowerClock_selfAdjoint_of_skew (show star V = -V from hV)
  obtain ⟨S₀, hS₀, hP⟩ := K₀.exists_spectrum_eq_closure P
    (lowerClock_baseClosure_selfAdjoint L T hT B) (fun u => by
      change HasDerivAt _ (Complex.I • ((-Complex.I) • lowerClock_baseAction L T B u)) 0
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      exact lowerClock_baseGroup_derivative L T hT B u)
  have hc₀ : IsGraphCore S₀.operator (collisionCore h.fullSignedRealization) := by
    rw [hP]
    exact lowerClock_graphCore_of_closure L T hT B
  obtain ⟨S₁, hS₁, hgraph₁⟩ := K₀.exists_perturbedSpectrum hS₀ hJ₀
  have he₁ : S₁.operator = addBoundedCollision S₀.operator J₀ := by
    apply LinearPMap.eq_of_eq_graph
    ext ⟨u,y⟩
    rw [← graphMem, ← graphMem, hgraph₁, addBoundedCollision_graph]
  obtain ⟨S, hS, hgraph⟩ := (K₀.perturb J₀ hJ₀).exists_perturbedSpectrum hS₁ hV₀
  have he : S.operator = addBoundedCollision S₁.operator V₀ := by
    apply LinearPMap.eq_of_eq_graph
    ext ⟨u,y⟩
    rw [← graphMem, ← graphMem, hgraph, addBoundedCollision_graph]
  refine ⟨S, hS, ?_⟩
  rw [he, he₁]
  exact addBoundedCollision_graphCore V₀ (addBoundedCollision_graphCore J₀ hc₀)

/-- The actual lower insertion is a canonical flow whose closed generator is
the closure of its derivative on the collision core. -/
def lowerClockInsertion (T : Carrier h.fullSignedRealization ϑ w)
    (hT : star T.op = -T.op) (B : ℝ) (V : Op h.fullSignedRealization.H)
    (hV : V.adjoint = -V) :
    Flow h.fullSignedRealization where
  run := (h.lowerClockSpliceGroup T hT B V hV).U
  zero := (h.lowerClockSpliceGroup T hT B V hV).zero
  group := fun s t u => ((h.lowerClockSpliceGroup T hT B V hV).add s t u).symm
  continuous := (h.lowerClockSpliceGroup T hT B V hV).continuous
  core := fun u hu => ⟨_, h.lowerClockSpliceGroup_derivative T hT B V hV ⟨u, hu⟩⟩
  closed := fun u y => by
    obtain ⟨S, hS, hc⟩ := h.lowerClock_spliceGroup_graphCore T hT B V hV
    exact lowerClock_derivative_closed hS hc u y

/-- The realized lower flow has exactly the canonical angular and total
matrix entries, on every finite test through the common count cutoff. -/
theorem exists_lowerClockInsertion
    (T : Carrier h.fullSignedRealization ϑ w) (hT : star T.op = -T.op)
    (d : ActiveBands.Data) (hrows : LowerOrdinaryRows h.fullSignedPackets A)
    (hr : OrdinaryBandReserve p A) :
    ∃ E > (0 : ℝ), ∀ B ∈ Ioc 0 E, ∃ F : Flow h.fullSignedRealization,
      F.entries (LowerClock.splice h.fullSignedPackets A ϑ d B T.op) := by
  obtain ⟨δ, hδ, C, hC, hsmall⟩ := lowerClock_full_smallGraph h hr
  obtain ⟨E, hE, hex⟩ := exists_lowerClock_small_spliceAction h.fullSignedRealization_generator
    T hT d h.ratio_eq h.mark_radius hrows hδ hC hsmall
  refine ⟨E, hE, fun B hB => ?_⟩
  obtain ⟨V, hV, _, hentry⟩ := hex B hB
  refine ⟨h.lowerClockInsertion T hT B V hV, ?_⟩
  intro N D u v y hu hv hNu hNv hy
  let u' : collisionCoreSubmodule h.fullSignedRealization := ⟨u, N, D, hu, hNu⟩
  let v' : collisionCoreSubmodule h.fullSignedRealization := ⟨v, N, D, hv, hNv⟩
  have he := hy.unique (h.lowerClockSpliceGroup_derivative T hT B V hV u')
  apply (hentry N u' v' hNu hNv _).mpr
  rw [he]

end FullCollisionCoreBounds
end QG.Scalar.Scattering
