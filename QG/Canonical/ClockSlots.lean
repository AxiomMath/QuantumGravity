import QG.Canonical.Controller

/-! Volume III · Use the same logarithm at the same address, with the same rate whenever
the occupied slot is the same. -/

noncomputable section
namespace QG.Canonical.Timing
open ScalarModel ScalarModel.Lab

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]
  {A : OscFrame w ι} {D : Ordinary A} {S δ : ℝ} {y : Means ι}
  {g : List (Step ι)} {l : List (ℝ × ℝ)}

structure Drive (H : Hilbert) (ι : Type) where
  generator : Step ι → Op H
  profile : (ℝ × ℝ) → ℝ → ℝ

variable (H : Circle D S δ y g l)

def Circle.slot (i : Fin g.length) := l.get (Fin.cast H.matched.symm i)

def Circle.partialGate (i : Fin g.length) (enabled : Bool) (u : ℝ) :=
  actionAt (H.rate i) (H.K i) enabled u

/-- Choose a step with a unique midpoint. The firing level then tests
the operation itself, on each translated clock fibre. -/
def uses (L : Drive x.H ι) :=
  ∀ i, H.K i = L.generator (g.get i) ∧ H.rate i = L.profile (H.slot i) ∧
    ∀ u ∈ Set.Icc (-1:ℝ) 4, progress (H.rate i) u = 1/2 ↔ S*u = (H.slot i).1

theorem Circle.endpoints (i : Fin g.length) (hS : 0 < S) :
    ∃ V : Unitary x.H x.H, does D V (g.get i) ∧ ∀ u ∈ Set.Icc (-1:ℝ) 4,
      H.partialGate i false u = 1 ∧
      progress (H.rate i) u ∈ Set.Icc (0:ℝ) 1 ∧
      (S*u ≤ (H.slot i).1 - (H.slot i).2 / 2 → H.partialGate i true u = 1) ∧
      ((H.slot i).1 + (H.slot i).2 / 2 ≤ S*u → H.partialGate i true u = unitaryOp V) := by
  obtain ⟨_,_,V,hv,step,_⟩ := H.gates i
  exact ⟨V,hv,fun _ hu => ⟨actionAt_disabled _, progress_mem (H.smooth i) hu,
    actionAt_before _ hS (H.smooth i) hu,
    fun ha => (actionAt_after _ hS (H.smooth i) hu ha).trans step⟩⟩

theorem uses.firing {L : Drive x.H ι} (h : uses H L) (i : Fin g.length)
    (hS : 0 < S) (a θ : ℝ) (ha : a/S + θ ∈ Set.Icc (-1:ℝ) 4) :
    progress (H.rate i) (a/S + θ) = 1/2 ↔ a + S * θ = (H.slot i).1 := by
  rw [(h i).2.2 _ ha, mul_add, mul_div_cancel₀ _ hS.ne']

end QG.Canonical.Timing
