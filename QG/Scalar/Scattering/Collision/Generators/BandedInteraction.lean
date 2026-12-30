import QG.Scalar.Scattering.Collision.Generators.BoundedInteraction
import QG.Scalar.Scattering.PairComparison.EnergyExhaustion

/-! Compatible bounded perturbations on an energy exhaustion. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition

namespace BoundedInteraction.Group

/-- A strongly continuous unitary group with the required derivatives on
a core has the spectrum of its self-adjoint closure. -/
theorem exists_spectrum_eq_closure {H : Hilbert} (G : Group H) (T : PartialOp H)
    (hT : IsSelfAdjoint T.closure)
    (hd : ∀ v : T.domain, HasDerivAt (fun t => G.U t v) (Complex.I • T v) 0) :
    ∃ S : Spectrum H, Stone S G.U ∧ S.operator = T.closure := by
  obtain ⟨S, hS⟩ := Boson.stone_exists G.U G.add G.continuous
  have hSop : IsSelfAdjoint S.operator := S.real (fun e => e) measurable_id
  have hc : T.IsClosable := hT.isClosed.isClosable.leIsClosable T.le_closure
  have hinto : T.closure ≤ S.operator := by
    apply LinearPMap.le_of_le_graph
    change (T.closure.graph : Set (H.E × H.E)) ⊆ (S.operator.graph : Set (H.E × H.E))
    rw [← hc.graph_closure_eq_closure_graph]
    apply closure_minimal _ hSop.isClosed
    rintro ⟨v,w⟩ hvw
    apply graphMem.mp
    obtain ⟨u, huv, huw⟩ := (LinearPMap.mem_graph_iff T).mp hvw
    change (u : H.E) = v at huv
    change T u = w at huw
    rw [← huv, ← huw]
    exact (hS.2 _ _).mp (hd u)
  have hback : S.operator ≤ T.closure := by
    have hform : T.closure.IsFormalAdjoint S.operator := by
      intro v w
      let v' : S.operator.domain := ⟨v, hinto.1 v.property⟩
      have hv : T.closure v = S.operator v' := hinto.2 rfl
      have hs := LinearPMap.adjoint_isFormalAdjoint hSop.dense_domain
      rw [LinearPMap.isSelfAdjoint_def.mp hSop] at hs
      exact (congrArg (fun a => ⟪a, (w : H.E)⟫_ℂ) hv).trans (hs v' w)
    have hle := hform.le_adjoint hT.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hT] at hle
  exact ⟨S, hS, le_antisymm hback hinto⟩

end BoundedInteraction.Group

namespace EnergyExhaustion.Family
open BoundedInteraction

variable {H : Hilbert} {ι : Type*} [SemilatticeSup ι] [Nonempty ι]

/-- The group on a fixed energy band. -/
def bandGroup (A : Family H ι) (d : ι) : BoundedInteraction.Group H where
  U := A.cutoffGroup d
  add := A.add d
  continuous := A.continuous d

/-- The global group of an energy exhaustion. -/
def exhaustionGroup (A : Family H ι) : BoundedInteraction.Group H where
  U := A.unitaryGroup
  add := A.unitaryGroup_add
  continuous := A.unitaryGroup_continuous

/-- Bounded perturbations which respect each smaller energy band produce
another exact unitary exhaustion. Bounds may depend on the upper band. -/
def perturb (A : Family H ι) (B : ι → Op H) (hB : ∀ d, IsSelfAdjoint (B d))
    (hclosed : ∀ d, IsClosed (A.core d : Set H.E))
    (hpres : ∀ d v, v ∈ A.core d → B d v ∈ A.core d)
    (hcompat : ∀ {d D}, d ≤ D → ∀ v, v ∈ A.core d → B D v = B d v) :
    Family H ι := by
  let V (d : ι) := (A.bandGroup d).perturb (B d) (hB d)
  have hlocal {d D : ι} (hd : d ≤ D) {v : H.E} (hv : v ∈ A.core d) (t : ℝ) :
      (V D).U t v ∈ A.core d ∧ (V D).U t v = (V d).U t v := by
    apply (A.bandGroup D).orbit_agrees (A.bandGroup d) (B D) (B d) (A.core d) (hclosed d) _ _ _ _ hv t
    · intro s w hw
      change A.cutoffGroup D s w ∈ A.core d
      rw [A.consistent hd hw s]
      exact A.preserves hw s
    · exact fun s w hw => A.consistent hd hw s
    · intro w hw
      rw [hcompat hd w hw]
      exact hpres d w hw
    · exact hcompat hd
  exact ⟨A.core, A.mono, A.dense, fun d => (V d).U, fun d => (V d).add,
    fun d => (V d).continuous, fun hv t => (hlocal le_rfl hv t).1, fun hd hv t => (hlocal hd hv t).2⟩

/-- On each smaller band the global perturbation has exactly the base
derivative plus the bounded term belonging to that band. -/
theorem perturb_hasDerivAt_iff (A : Family H ι) (B : ι → Op H) (hB : ∀ d, IsSelfAdjoint (B d))
    (hclosed : ∀ d, IsClosed (A.core d : Set H.E))
    (hpres : ∀ d v, v ∈ A.core d → B d v ∈ A.core d)
    (hcompat : ∀ {d D}, d ≤ D → ∀ v, v ∈ A.core d → B D v = B d v)
    {d : ι} {v w : H.E} (hv : v ∈ A.core d) :
    HasDerivAt (fun t => (A.perturb B hB hclosed hpres hcompat).unitaryGroup t v) (Complex.I • w) 0 ↔
      HasDerivAt (fun t => A.unitaryGroup t v) (Complex.I • (w - B d v)) 0 := by
  rw [(A.perturb B hB hclosed hpres hcompat).unitaryGroup_hasDerivAt_iff le_rfl hv 0,
    A.unitaryGroup_hasDerivAt_iff le_rfl hv 0]
  exact (A.bandGroup d).orbit_hasDerivAt_zero_iff (B d) v w

end EnergyExhaustion.Family
end QG.Scalar.Scattering
