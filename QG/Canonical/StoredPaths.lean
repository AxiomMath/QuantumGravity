import QG.ScalarModel.Entanglement

/-! Theorem 7 · Sum both terms on each of the four old oscillator planes. The same layout,
reset, displacements, packets and field operations enter both calculations. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
open scoped Classical Matrix.Norms.Frobenius
namespace QG.Canonical
open QG.ScalarModel

section Entanglement
namespace Paths
open QG.ScalarModel.Paths

variable {c : Constants} {x : Realized c}

variable {l : Layout} {r : ℝ} (w : Field x) (R : Reset l r c)

set_option autoImplicit false in
structure Stored (w : Field x) (R : Reset l r c) (L : ℝ) where
  memory : Hilbert
  H : Hilbert
  J : Split x.H memory H
  blank : State H
  old : (ScalarModel.Paths.Slot → ℝ) → (ScalarModel.Paths.Slot → ℝ) → Unitary memory memory
  regular : ∀ v, Continuous (fun z : (ScalarModel.Paths.Slot → ℝ) × (ScalarModel.Paths.Slot → ℝ) => old z.1 z.2 v)
  weyl : ∀ a b u v, unitaryOp (old a b) * unitaryOp (old u v) =
    cis ((∑ i, (a i * v i - b i * u i)) / 2) • unitaryOp (old (a+u) (b+v))
  complete : generated {T | ∃ a b, T = unitaryOp (old a b)} = Set.univ
  swap : ∀ a b u v C, (∀ s t, Commute C (unitaryOp (displacement w R L s t))) →
    blank.read (J.left.pull (unitaryOp (displacement w R L a b) * C) *
      J.right.pull (unitaryOp (old u v))) =
      resetValue R a b * ev x.o (unitaryOp (displacement w R L u v) * C)

variable {w R} {L : ℝ} (s : Stored w R L)

def reading (s : Stored w R L) (h : Path → Test) (dt : ℝ) (a b : Bool → ℝ)
    (i : Path) (y : Outcome) :=
  s.J.left.pull (exportOp w R L a b y * unitaryOp (x.wait dt) * unitaryOp (load w l r L h i))

def flight (s : Stored w R L) (h : Path → Test) (dt : ℝ) := reading s h dt 1 1

def encoding (s : Stored w R L) (t : Bool → ℝ) (i a : Path) :=
  let first := fun b => unitaryOp (pathOp (l := l) (r := r) w L 1 (b,0))
  s.J.left.pull
    (turn w R L (t false) false a.1 i.1 * turn w R L (t true) true a.2 i.2 *
      first false * first true)

/-- Charge the coherent entries together, then sum over the returned
controls. Test the energy on the physical system and number at the cut. -/
def transfer (s : Stored w R L) (B : ℝ) :=
  gates w R L ∧
    (∀ i a k, encoding s 1 i a (s.blank.vec k) =
      if a = (0,0) then s.J.left.pull (unitaryOp (load w l r L 0 i)) (s.blank.vec k)
        else 0) ∧
    ∀ t, fractions t → ∀ v : Input.E, ‖v‖ ≤ 1 → ∀ b > (0:ℝ),
      let f := fun e => (↑(max 0 (min e b)) : ℂ)
      let price := fun T : Op x.H => ∑ a : Path,
        let C := ∑ i, v i • encoding s t i a
        (s.blank.read (C.adjoint * s.J.left.pull T * C)).re
      price (x.D.energy.bounded f) ≤ B*L ∧
        price (pullOp x.J.symm (x.F.number.bounded f)) ≤ B*L^2

/-- Keep superpositions before charging the true field mean. Sum every
flag, including the two local failures and the joint failure. -/
def readingCost (s : Stored w R L) (h : Path → Test) (dt B : ℝ) :=
  ∀ a b, fractions a → fractions b → ∀ v : Input.E, ‖v‖ ≤ 1 → ∀ k > (0:ℝ),
    let T := x.D.energy.bounded (fun e => ↑(max 0 (min e k)) : ℝ → ℂ)
    (∑ y : Outcome,
      let M := ∑ i, v i • reading s h dt a b i y
      (s.blank.read (M.adjoint * s.J.left.pull T * M)).re) ≤ B*L

def GateAt (s : Stored w R L) (h : Path → Test) (b τ B δ : ℝ) :=
  ∃ (Y : Hilbert) (J : Split Out s.H Y) (Φ Ψ : Pull Input Y),
    (∀ A C i j, ⟪ket i, Φ (J.left.pull A * J.right.pull C) (ket j)⟫_ℂ =
      ∑ a, ∑ d, ⟪ket a,A (ket d)⟫_ℂ *
        s.blank.read ((flight s h (τ/L+b) i a).adjoint * C * flight s h (τ/L+b) j d)) ∧
    (∀ A C i j, ⟪ket i, Ψ (J.left.pull A * J.right.pull C) (ket j)⟫_ℂ =
      ⟪target x l r τ i, A (target x l r τ j)⟫_ℂ * s.blank.read C) ∧
    ErrorLE Φ Ψ δ ∧ readingCost s h (τ/L+b) B ∧
    (τ = Real.pi*c.hbar/|delta x l r| →
      |(ev plus (Φ (J.left.pull (witness x l r τ)))).re + 1| ≤ δ) ∧
    ∀ ρ : State Input, ∃ σ y, Reduced Φ ρ σ ∧
      Reduced (J.right.pull ∘ s.J.left.pull) σ y ∧ MeanBound y x.D.energy (B*L)

def jointAxis (s : Stored w R L) (a b u v : ScalarModel.Paths.Slot → ℝ) (C : Op x.H) :=
  s.J.left.pull (unitaryOp (displacement w R L a b) * C) * s.J.right.pull (unitaryOp (s.old u v))

/-- Exchange precisely the designated ports and carry the commutant along.
The same pre-swap product state is used at each prefix. -/
def resetCost (s : Stored w R L) (B : ℝ) :=
  ∃ (ρ : State s.H) (U : Finset ScalarModel.Paths.Slot → Unitary s.H s.H),
    (∀ A u v, ρ.read (s.J.left.pull A * s.J.right.pull (unitaryOp (s.old u v))) =
      ev x.o A * resetValue R u v) ∧
    (∀ A, s.blank.read A = ρ.read (pullOp (U Finset.univ) A)) ∧
    ∀ S,
      (∀ a b u v C, (∀ j k, Commute C (unitaryOp (displacement w R L j k))) →
        pullOp (U S) (jointAxis s a b u v C) =
          jointAxis s (replaceSlots S a u) (replaceSlots S b v)
            (replaceSlots S u a) (replaceSlots S v b) C) ∧
      ∃ σ, Reduced (pullOp (U S) ∘ s.J.left.pull) ρ σ ∧ MeanBound σ x.D.energy (B/L)

def PrefixCost (s : Stored w R L) (h : Path → Test) (B : ℝ) :=
  resetCost s B ∧ transfer s B ∧ (∃ σ, Reduced s.J.left.pull s.blank σ ∧ MeanBound σ x.D.energy (B/L)) ∧
    ∀ i : Path, ∀ t, fractions t → ∀ e ∈ Set.Icc (0:ℝ) 1,
      let a := t false • legLoad l r (false,i.1) + t true • legLoad l r (true,i.2)
      ∃ ρ, Reduced (s.J.left.pull ∘ pullOp (w.W (dilate L
        (amplitude c.hbar (L • a + e • momentumPulse (h i)))))) s.blank ρ ∧
        MeanBound ρ x.D.energy (B*L) ∧ MeanBound ρ x.F.number (B*L^2) ∧
          ∃ ρ₀, Reduced (pullOp x.J.symm) ρ ρ₀ ∧ MeanBound ρ₀ x.F.number (B*L^2)

end Paths

end Entanglement

end QG.Canonical
