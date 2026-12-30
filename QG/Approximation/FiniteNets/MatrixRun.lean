import QG.Approximation.GramKernels.Snapshot

/-! Expand every time factor exactly on a finite set of spectral lines. The complement propagates by the identity. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {k : ℕ} {x : H.E} {A : Snapshot H}

namespace Snapshot

theorem act_append (A : Snapshot H) (u w : List Pulse) (x : H.E) :
    A.act (u ++ w) x = A.act u (A.act w x) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [List.cons_append, act, ih, act]

theorem ReadyAt.act (h : A.ReadyAt x) (w : List Pulse) : A.ReadyAt (A.act w x) := by
  intro a u
  rw [← act_append, ← act_append]
  exact h a (u ++ w)

end Snapshot

namespace Levels

variable (d : Levels k) (A : Snapshot H) (v : Fin k → H.E)

def offset (ζ : Cutoffs.Date) (i : Fin k) := heatFactor ζ (d.val i) - 1

def run : List ProductLetter → H.E
  | [] => v d.base
  | .generator :: w => lineSum v (fun i => d.val i) (run w)
  | .time ζ :: w => run w + lineSum v (d.offset ζ) (run w)
  | .displacement z :: w => A.act [.move z] (run w)
  | .field z :: w => A.act [.field z] (run w)

variable {A v}

theorem ready (hv : ∀ i, A.ReadyAt (v i)) (w : List ProductLetter) :
    A.ReadyAt (d.run A v w) := by
  induction w with
  | nil => exact hv _
  | cons l w ih =>
    cases l with
    | generator => exact (Snapshot.ReadyAt.sum hv _).1
    | time ζ => exact (ih.add (Snapshot.ReadyAt.sum hv _).1).1
    | displacement z => exact ih.act [.move z]
    | field z => exact ih.act [.field z]

variable {g s : ℕ} {hbar : ℝ} {hh : 0 < hbar} {B : Resolution g s}
    {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {E : Spectrum H}

theorem products (hv : ∀ i, (finiteCut hh B U).ReadyAt (v i)) (he : LineLaw v d.val E)
    (w : List ProductLetter) :
    productGraph hh B U E w (v d.base) (d.run (finiteCut hh B U) v w) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    refine ⟨_,ih,?_⟩
    cases l with
    | generator => exact he.energy _
    | time ζ => exact he.time ζ _
    | displacement z => rw [run, Snapshot.act_move]; rfl
    | field z => exact d.ready hv w (.field z) []

theorem computed_run (hv : ∀ i, (finiteCut hh B U).ReadyAt (v i)) (he : LineLaw v d.val E)
    (n : ℕ) (w : Cutoffs.Mixed n) (z : Cutoffs.Sample n) :
    computed hh B U ⟨0,E,v d.base⟩ n w z =
      d.run (finiteCut hh B U) v (w.map (sampleLetter hbar z)) :=
  computed_eq (d.products hv he _)

end Levels
end QG.Approximation
