import QG.Approximation.FiniteNets.CompactAction

/-! Action and estimates for one mark on the regular domain. Bounds use the true continuum energy for both the finite matrix and the original operator. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition

variable {H : Hilbert} {E : Spectrum H} {A : Snapshot H} {x y : H.E}
    {p q k : ℕ} {K : Set Label} {C : ℝ}

def PulseIn (K : Set Label) := {a : Pulse | a.label ∈ K}

def now (A : Snapshot H) (a : Pulse) (x : H.E) := A.act [a] x

structure PulseBound (E : Spectrum H) (A : Snapshot H) (K : Set Label)
    (p q : ℕ) (C : ℝ) : Prop where
  higher : p+1 ≤ q
  large : 1 + 2^p * 2 ≤ C
  preserves : Preserved A (regularSet E)
  bound : ∀ a ∈ PulseIn K, ∀ x ∈ regularSet E, grade E p (now A a x) ≤ C * grade E q x
  small : ∀ x ∈ regularSet E, TotallyBounded ((fun a => now A a x) '' PulseIn K)

theorem PulseBound.ones (h : PulseBound E A K p q C) : 1 ≤ C :=
  (le_add_of_nonneg_right (by positivity)).trans h.large

theorem now_sub (h : Preserved A (regularSet E)) (a : Pulse)
    (hx : x ∈ regularSet E) (hy : y ∈ regularSet E) :
    now A a x - now A a y = now A a (x-y) :=
  (applied_eq (graphSub (h.ready hx a []) (h.ready hy a []))).symm

def realAction (A : Snapshot H) (E : Spectrum H) : ProductLetter → H.E → H.E
  | .generator, x => applied E.operator x
  | .time ζ, x => flight E ζ x
  | .displacement z, x => now A (.move z) x
  | .field z, x => now A (.field z) x

def rankAction (A : Snapshot H) (d : Levels k) (v : Fin k → H.E) : ProductLetter → H.E → H.E
  | .generator, x => lineSum v (fun i => d.val i) x
  | .time ζ, x => x + lineSum v (d.offset ζ) x
  | .displacement z, x => now A (.move z) x
  | .field z, x => now A (.field z) x

def StepBound (E : Spectrum H) (p q : ℕ) (C : ℝ) (f : H.E → H.E) :=
  (∀ x ∈ regularSet E, f x ∈ regularSet E ∧ grade E p (f x) ≤ C * grade E q x) ∧
  (∀ x y, x ∈ regularSet E → y ∈ regularSet E → f x - f y = f (x-y))

theorem step_distance {f : H.E → H.E} (hf : StepBound E p q C f)
    (hp : E.nonnegative) (hx : x ∈ regularSet E) (hy : y ∈ regularSet E) :
    dist (f x) (f y) ≤ C * grade E q (x-y) := by
  rw [dist_eq_norm_sub,hf.2 _ _ hx hy]
  obtain ⟨hu,hb⟩ := hf.1 _ (reg_sub hx hy)
  exact (le_grade hp hu _).trans hb

namespace PulseBound
variable (h : PulseBound E A K p q C)
include h

theorem action {a} (ha : a ∈ PulseIn K) : StepBound E p q C (now A a) :=
  ⟨fun _ hx => ⟨h.preserves.act hx _,h.bound a ha _ hx⟩, fun _ _ => now_sub h.preserves a⟩

theorem increase (hp : E.nonnegative) (hx : x ∈ regularSet E) {r : ℕ} (hr : r ≤ q)
    {c : ℝ} (hc : c ≤ C) : c * grade E r x ≤ C * grade E q x :=
  mul_le_mul hc (grade_mono hp hx hr) (grade_nonneg ..) (zero_le_one.trans h.ones)

theorem real (hp : E.nonnegative) {l} (hl : Accepts K l) :
    StepBound E p q C (realAction A E l) := by
  cases l with
  | displacement z => exact h.action (a := .move z) hl
  | field z => exact h.action (a := .field z) hl
  | generator =>
    refine ⟨fun x hx => ⟨(reg_energy hp hx).2.1,((reg_energy hp hx).2.2 p).trans
      (h.increase hp hx h.higher ?_)⟩,fun x y hx hy =>
      (applied_eq (graphSub (reg_energy hp hx).1 (reg_energy hp hy).1)).symm⟩
    exact le_trans (by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := p)]) h.large
  | time ζ =>
    refine ⟨fun x hx => ⟨(reg_flight hx ζ).1,((reg_flight hx ζ).2 p).trans ?_⟩,
      fun x y _ _ => (map_sub (flight E ζ) x y).symm⟩
    exact (grade_mono hp hx ((Nat.le_succ p).trans h.higher)).trans
      (le_mul_of_one_le_left (grade_nonneg ..) h.ones)

end PulseBound
end QG.Approximation
