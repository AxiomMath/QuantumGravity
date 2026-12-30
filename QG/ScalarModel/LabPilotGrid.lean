import QG.ScalarModel.LabHistory

/-! Volume III · Printing and reading the grid. The clock shifts are those used in the
logarithmic drive. The confidence bounds apply on the undisturbed history through both
opening faces. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace Lab
variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}

variable {A : OscFrame w ι} {L : Pilot ι} {n : ℕ}

structure PilotGrid (A : OscFrame w ι) (L : Pilot ι) (n : ℕ) where
  last : Pilot ι
  relay : Fin (n+1) → Pilot ι
  source : Dials A L
  endRead : Dials A last
  clock : ∀ i, Dials A (relay i)
  endSwitch : ℝ → ℝ
  y : Means ι

def gridPoint (S : ℝ) (n : ℕ) (i : Fin (n+1)) :=
  ((i.val:ℝ) * link S n) • axis 2

def places (R : Wiring ι) (s : Program) (n : ℕ) : Set ι :=
  Set.range (Function.uncurry (R.origin s)) ∪
  (⋃ i ≤ n, Set.range (Function.uncurry (R.chain i))) ∪
  Set.range (Function.uncurry (R.stage s)) ∪
  (⋃ k, Set.range (Function.uncurry (R.port s k))) ∪
  Set.range (fun p : Bool × Bool × Fin 4 => R.memories s p.1 p.2.1 p.2.2)

variable (Q : PilotGrid A L n)

def gridModes : Set ι :=
  Set.range L ∪ Set.range Q.last ∪ ⋃ i, Set.range (Q.relay i)

def stencil (R : Wiring ι) (F : ι → Slice) (s : Program) (S C : ℝ) :=
  let d := c.length * cell S n
  printed F L (c.length • sourcePoint s S n) d C ∧
  printed F Q.last (c.length • readPoint s S) d C ∧
  (∀ i, printed F (Q.relay i) (c.length • gridPoint S n i) d C) ∧
  Disjoint (gridModes Q) (places R s n)

def lighting (s : Program) (S C : ℝ) (tag : ℤ) (u : ℝ → ℝ) :=
  tag % 3 = 0 ∧ |(tag:ℝ)| + 2 ≤ C ∧ switchAt s.accept (offer s S n) (cell S n) u ∧
  switchAt true (terminal s S n .second) (cell S n) Q.endSwitch ∧
  (∀ i k, ContDiff ℝ (k:ℕ) (Q.y i)) ∧
  ∀ t ∈ Set.Icc (-1:ℝ) 4,
    (∀ i, i ∉ gridModes Q → Q.y i t = 0) ∧
    |S*deriv u (S*t)| + |S*deriv Q.endSwitch (S*t)| ≤ C*n ∧
    ∀ l, Q.y (L l) t = gain n * targetRow S tag u (S*t) l ∧
      Q.y (Q.last l) t = gain n * targetRow S (tag+1) Q.endSwitch (S*t) l ∧
      ∀ i, Q.y (Q.relay i l) t = gain n * targetRow S (tag+2) (fun _ => 0) (S*t) l

def simultaneousClocks (S δ : ℝ) (tag : ℤ) (u : ℝ → ℝ) (a : ℝ) (ρ : State x.H) :=
  covers Q.source ρ n (targetRow S tag u a) δ ∧
  covers Q.endRead ρ n (targetRow S (tag+1) Q.endSwitch a) δ ∧
    ∀ i, covers (Q.clock i) ρ n (targetRow S (tag+2) (fun _ => 0) a) δ

def timing (s : Program) (S δ : ℝ) (tag : ℤ) (u : ℝ → ℝ) (t : ℝ)
    (σ : State x.H) (o : Opening A) :=
  (∀ a ∈ Set.Icc (-S) t, ∃ ρ, Reduced (waitMap x ((a+S)*c.length)) σ ρ ∧
    simultaneousClocks Q S δ tag u a ρ) ∧
  ∀ α ∈ allowed, ∀ a ∈ Set.Icc t (terminal s S n .second + window S n),
    ∃ ρ, Reduced (o.localOutput (a-t)) α ρ ∧ simultaneousClocks Q S δ tag u a ρ

theorem everyRelay {S δ a : ℝ} {tag : ℤ} {u : ℝ → ℝ} {ρ : State x.H}
    (h : simultaneousClocks Q S δ tag u a ρ) (i : Fin (n+1)) :
    covers (Q.clock i) ρ n (targetRow S (tag+2) (fun _ => 0) a) δ :=
  h.2.2 i

end Lab

end QG.ScalarModel
