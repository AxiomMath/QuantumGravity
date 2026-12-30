import QG.Approximation.FiniteNets.PlaceLines

/-! Successive domains on invariant spaces. In particular, the mixing theorem applies on the full occupation carrier at every site. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {H : Hilbert} {g s k r : ℕ} {hbar : ℝ} {A : Snapshot H} {x : H.E}

structure Preserved (A : Snapshot H) (S : Set H.E) : Prop where
  move : ∀ z {x}, x ∈ S → A.W z x ∈ S
  field : ∀ z {x}, x ∈ S → ∃ y ∈ S, Graph (A.X z) x y

namespace Preserved

variable {S : Set H.E} (h : Preserved A S)
include h

theorem step (hx : x ∈ S) (a : Pulse) :
    applied (A.rule a) x ∈ S ∧ Graph (A.rule a) x (applied (A.rule a) x) := by
  cases a with
  | move z =>
    have hg : Graph (A.rule (.move z)) x (A.W z x) := (Recognition.everywhereGraph _).mpr rfl
    rw [applied_eq hg]
    exact ⟨h.move z hx,hg⟩
  | field z =>
    obtain ⟨y,h₁,h₂⟩ := h.field z hx
    rw [Snapshot.rule,applied_eq h₂]
    exact ⟨h₁,h₂⟩

theorem act (hx : x ∈ S) (u : List Pulse) : A.act u x ∈ S := by
  induction u with
  | nil => exact hx
  | cons a u ih => exact (h.step ih a).1

theorem ready (hx : x ∈ S) : A.ReadyAt x := fun a u => (h.step (h.act hx u) a).2

end Preserved

def rapid (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s)) :=
  {x : H.E | QG.Oscillator.SmoothFamily hh U (fun _ : Unit => x)}

theorem finite_preserved (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s)) :
    Preserved (finiteCut hh B U) (rapid hh U) := by
  refine ⟨fun z x hx => QG.Oscillator.SmoothFamily.disp hx B continuous_const,?_⟩
  intro z x hx
  obtain ⟨y,hy,hg⟩ := QG.Oscillator.SmoothFamily.field hx B (continuous_const (y := z))
  exact ⟨y (),by change QG.Oscillator.SmoothFamily hh U (fun _ : Unit => y ()); rwa [show (fun _ : Unit => y ()) = y from rfl],hg ()⟩

theorem BandSupport.rapid {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)}
    (h : BandSupport (occupationBasis hh U) r x) : x ∈ rapid hh U := by
  rw [← h.eq_sum]
  exact bandVector_smooth (X := Unit) hh U r _

theorem osc_infinite (c : Constants) (A : Counts) :
    ¬FiniteDimensional ℂ (oscillatorSpace (A.g+A.s)).E := by
  intro h
  let := occ_infinite A
  exact Module.Finite.not_linearIndependent_of_infinite _ (unitBasis c A).orthonormal.linearIndependent

end QG.Approximation
