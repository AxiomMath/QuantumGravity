import QG.Approximation.Regulators.Eigenlines

/-! Equal-time letters and their actual graphs on the two carriers. Values of partial operators will only be used on these graphs. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator

inductive Pulse where
  | move (z : Label)
  | field (z : Label)

def Pulse.label : Pulse → Label
  | .move z | .field z => z

structure Snapshot (H : Hilbert) where
  W : Label → Unitary H H
  X : Label → PartialOp H

variable {H : Hilbert} {hbar : ℝ} {g s k : ℕ}

def current (D : Dynamics H hbar) : Snapshot H :=
  ⟨fun z => D.S.act (.disp z), fun z => (D.field z).operator⟩

def finiteCut (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s)) : Snapshot H :=
  ⟨disp hh B U, fun z => (fields hh B U z).operator⟩

namespace Snapshot

variable (A : Snapshot H)

def rule : Pulse → PartialOp H
  | .move z => everywhere (A.W z).toLinearIsometry.toContinuousLinearMap
  | .field z => A.X z

def act : List Pulse → H.E → H.E
  | [], x => x
  | a :: u, x => applied (A.rule a) (act u x)

@[simp] theorem act_nil (x : H.E) : A.act [] x = x := rfl

@[simp] theorem act_move (z : Label) (u : List Pulse) (x : H.E) :
    A.act (.move z :: u) x = A.W z (A.act u x) := by
  rw [act,rule]
  exact applied_eq ((Recognition.everywhereGraph _).mpr rfl)

def ReadyAt (x : H.E) : Prop :=
  ∀ a u, Graph (A.rule a) (A.act u x) (A.act (a :: u) x)

end Snapshot

variable {x y : H.E} {A : Snapshot H}

theorem graph_sum_two {F : PartialOp H} {u v : H.E} (h : Graph F x y) (g : Graph F u v) :
    Graph F (x + u) (y + v) :=
  Recognition.graphMem.mpr (F.graph.add_mem (Recognition.graphMem.mp h) (Recognition.graphMem.mp g))

theorem Snapshot.ReadyAt.add (hx : A.ReadyAt x) (hy : A.ReadyAt y) :
    A.ReadyAt (x+y) ∧ ∀ u, A.act u (x+y) = A.act u x + A.act u y := by
  have he (u : List Pulse) : A.act u (x+y) = A.act u x + A.act u y := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      rw [Snapshot.act,ih,applied_eq (graph_sum_two (hx a u) (hy a u))]
  exact ⟨fun a u => by rw [he, he]; exact graph_sum_two (hx a u) (hy a u),he⟩

theorem Snapshot.ReadyAt.sum {ι : Type} [Fintype ι] {v : ι → H.E}
    (h : ∀ i, A.ReadyAt (v i)) (c : ι → ℂ) :
    A.ReadyAt (∑ i, c i • v i) ∧
      ∀ u, A.act u (∑ i, c i • v i) = ∑ i, c i • A.act u (v i) := by
  have he (u : List Pulse) : A.act u (∑ i, c i • v i) = ∑ i, c i • A.act u (v i) := by
    induction u with
    | nil => rfl
    | cons a u ih =>
      rw [Snapshot.act,ih,applied_eq (QG.Spectral.graphSum Finset.univ c (fun i => h i a u))]
  exact ⟨fun a u => by rw [he, he]; exact QG.Spectral.graphSum Finset.univ c (fun i => h i a u),he⟩

end QG.Approximation
