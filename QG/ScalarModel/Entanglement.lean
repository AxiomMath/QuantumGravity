import QG.ScalarModel.Newton
import QG.ScalarModel.Canonical

/-! Theorem 7. Four fresh paths, their old memories, exact wait and the erasure-scored
witness. The errors displace commuting scalar momenta. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
namespace Paths
abbrev Path := Fin 2 × Fin 2
abbrev Slot := Bool × Fin 2
abbrev Outcome := Option (Fin 2) × Option (Fin 2)
abbrev Input := Register Path
abbrev Out := Register Outcome

variable {c : Constants} {x : Realized c}

structure Layout where
  bump : Test
  u : ℝ
  v : ℝ
  positive : 0 < u ∧ 0 < v
  compact : radialTest bump
  f : Slot → Test
  translate : ∀ ij r, f ij r = bump
    (r - ((if ij.2 = 0 then u else -u) • axis 0 + (if ij.1 then -v else v) • axis 1))
  separate : Pairwise fun i j => Disjoint (tsupport (f i)) (tsupport (f j))

def jointLoad (l : Layout) (r : ℝ) (a : Path) :=
  r • momentumPulse (l.f (false,a.1) + l.f (true,a.2))

def legLoad (l : Layout) (r : ℝ) (i : Slot) := r • momentumPulse (l.f i)
def energy (x : Realized c) (l : Layout) (r : ℝ) (a : Path) :=
  x.Q.cutoff.chart.energy (jointLoad l r a)

def delta (x : Realized c) (l : Layout) (r : ℝ) :=
  energy x l r (0,0) + energy x l r (1,1) - energy x l r (0,1) - energy x l r (1,0)

def cross (l : Layout) :=
  let C := fun i j => linkEnergy (l.f (false,i)) (l.f (true,j))
  C 0 0 + C 1 1 - C 1 0 - C 0 1

def distanceCombination (l : Layout) :=
  2*(∫ y, l.bump y^2)^2/(4*Real.pi) *
    ((2*l.v)⁻¹ - (2*Real.sqrt (l.u^2+l.v^2))⁻¹)

def SmallLoads (x : Realized c) (l : Layout) (r b : ℝ) :=
  ∀ t : Slot → ℝ, (∀ i, |t i| ≤ 1) →
    let p := ∑ i, (t i*r) • l.f i
    let z := momentumPulse p
    smallData x.Q.cutoff.chart.radius z ∧ (∀ y, 7*Real.pi*c.G * newton p y < 1) ∧
      (∫ k, (c.hbar*‖k‖/c.mass)^2 * sq (amplitude c.hbar z) k) < b

structure Reset (l : Layout) (r : ℝ) (c : Constants) where
  packet : Slot → ℝ → ℝ
  fresh : ∀ i, (∀ n : ℕ, ContDiff ℝ n (packet i)) ∧ tsupport (packet i) ⊆ Set.Ioo (-1) 1 ∧
    Function.Even (packet i) ∧ (∫ s, packet i s ^ 2) = 1
  q : Slot → Label
  plane : ∀ i, SliceSupport (q i).1 (tsupport (l.f i)) ∧
    SliceSupport (q i).2 (tsupport (l.f i)) ∧ sigma (legLoad l r i) (q i) = c.hbar
  α : ℝ → ℝ
  collar : (∀ n : ℕ, ContDiff ℝ n α) ∧ ∀ y,
    α y ∈ Set.Icc 0 (Real.pi/2) ∧ (|y| ≤ 1/8 → α y = Real.pi/2) ∧
      (1/4 ≤ |y| → α y = 0)

variable {l : Layout} {r : ℝ} (w : Field x) (R : Reset l r c)

def displacement (L : ℝ) (a b : Slot → ℝ) :=
  w.W (dilate L (amplitude c.hbar (∑ i, (a i • R.q i + b i • legLoad l r i))))

def resetValue (a b : Slot → ℝ) :=
  ∏ i, ∫ y, R.packet i y * cis (a i * (y - b i/2)) * R.packet i (y - b i)

structure Stored (w : Field x) (R : Reset l r c) (L : ℝ) where
  memory : Hilbert
  H : Hilbert
  J : Split x.H memory H
  blank : State H
  old : (Slot → ℝ) → (Slot → ℝ) → Unitary memory memory
  regular : ∀ v, Continuous (fun z : (Slot → ℝ) × (Slot → ℝ) => old z.1 z.2 v)
  weyl : ∀ a b u v, unitaryOp (old a b) * unitaryOp (old u v) =
    cis ((∑ i, a i * v i - b i * u i)/2) • unitaryOp (old (a+u) (b+v))
  complete : generated {T | ∃ a b, T = unitaryOp (old a b)} = Set.univ
  swap : ∀ a b u v C, (∀ s t, Commute C (unitaryOp (displacement w R L s t))) →
    blank.read (J.left.pull (unitaryOp (displacement w R L a b) * C) *
      J.right.pull (unitaryOp (old u v))) =
      resetValue R a b * ev x.o (unitaryOp (displacement w R L u v) * C)

/-- The angle may be turned on independently at the two laboratories.
The conditional inverse translations include the partial shifts. -/
def pathOp {l : Layout} {r : ℝ} (L b : ℝ) (i : Slot) :=
  w.W ((b*L) • dilate L (amplitude c.hbar (legLoad l r i)))

def pathMeter (L : ℝ) (b : Bool) :=
  w.Φ (dilate L (amplitude c.hbar (R.q (b,1))))

def moveTo (w : Field x) (l : Layout) (r L : ℝ) (b : Bool) (i : Fin 2) :=
  if i = 0 then (1 : Op x.H) else
    unitaryOp (pathOp (l := l) (r := r) w L 1 (b,1)) *
    (unitaryOp (pathOp (l := l) (r := r) w L 1 (b,0))).adjoint

def stripUnit (L : ℝ) (b : Bool) (i j : Fin 2) :=
  let P := (pathMeter w R L b).P {z | |z/L| < 1/4}
  moveTo w l r L b i * P * (moveTo w l r L b j).adjoint

/-- Exponentiate the antisymmetric projection of the two-level swap,
using the same angle on the two strips. The external indices are qubit
output and input. The correction has support in the two collars. -/
def turn (L t : ℝ) (b : Bool) (a i : Fin 2) :=
  let f := (pathMeter w R L b).bounded (fun y => (cis (-2*t*R.α (y/L))-1)/2)
  let U := moveTo w l r L b
  (if a = i then (1 : Op x.H) else 0) +
    ∑ j : Fin 2, ∑ k : Fin 2,
      let fixed := if j = k ∧ a = i then (1:ℂ) else 0
      let crossed := if j = i ∧ a = k then (1:ℂ) else 0
      (fixed - crossed) • (U j * f * (U k).adjoint)

def gates (L : ℝ) :=
  ∀ b, let E := stripUnit w R L b
       (∀ i j k p, (E i j).adjoint = E j i ∧
          E i j * E k p = if j = k then E i p else 0) ∧
       ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i j, let U := turn w R L t b
         (∑ a, (U a i).adjoint * U a j) = (if i = j then 1 else 0) ∧
         (∑ a, U i a * (U j a).adjoint) = if i = j then 1 else 0

def extract (L a b : ℝ) (s : Bool) (i : Option (Fin 2)) : Op x.H :=
  let X := pathMeter w R L s
  let angle := fun y => a * R.α y
  match i with
  | some j => unitaryOp (pathOp (l := l) (r := r) w L b (s,j)).symm *
    X.bounded (fun y => ↑(Real.sin (angle (y/L-j.val))))
  | none => X.bounded (fun y => ↑(Real.cos (angle (y/L)) * Real.cos (angle (y/L-1))))

def exportOp (L : ℝ) (a b : Bool → ℝ) (y : Outcome) :=
  extract w R L (a false) (b false) false y.1 * extract w R L (a true) (b true) true y.2

def corrected (E : Path → ℝ) (t : ℝ) (i : Path) :=
  cis (t * (E (i.1,0) + E (0,i.2) - E (0,0)))

def hadamard (i j : Fin 2) : ℝ := (if i=1 ∧ j=1 then -1 else 1) / Real.sqrt 2

def target (x : Realized c) (l : Layout) (r τ : ℝ) (i : Path) : (Register Outcome).E :=
  forward c.hbar τ (energy x l r i) • ket (some i.1,some i.2)

def bellPreimage (x : Realized c) (l : Layout) (r τ : ℝ) : Out.E :=
  ∑ i : Path, (conj (corrected (energy x l r) (τ/c.hbar) i) *
    (hadamard i.1 i.2 / Real.sqrt 2 : ℝ)) • ket (some i.1,some i.2)

def witness (x : Realized c) (l : Layout) (r τ : ℝ) : Op Out :=
  let φ := bellPreimage x l r τ
  (∑ i : Path, diag (some i.1,some i.2)) - (2 : ℂ) • outer φ φ

def plus : Input.E := (1/2 : ℝ) • ∑ i : Path, ket i

def NoSeparableGain (A : Op Out) : Prop :=
  ∀ u v : (Register (Option (Fin 2))).E,
    let ψ : Out.E := ∑ i : Outcome, (u i.1 * v i.2) • ket i
    0 ≤ (ev ψ A).re

/-- Each perturbation changes a scalar momentum in a fixed smooth span. -/
def ErrorClass (L : ℕ → ℝ) (h : ℕ → Path → Test) (b : ℕ → ℝ) :=
  Tendsto L atTop atTop ∧ Tendsto (fun n => L n * b n) atTop (𝓝 0) ∧
  (∃ (m : ℕ) (f : Fin m → Test), ∀ n i, h n i ∈ Submodule.span ℝ (Set.range f)) ∧
  ∀ i, Tendsto (fun n => h n i) atTop (𝓝 0)

variable {w R} {L : ℝ} (s : Stored w R L)

def load (w : Field x) (l : Layout) (r L : ℝ) (h : Path → Test) (i : Path) :=
  w.W (dilate L (amplitude c.hbar (L • jointLoad l r i + momentumPulse (h i))))

def reading (s : Stored w R L) (h : Path → Test) (dt : ℝ) (a b : Bool → ℝ)
    (i : Path) (y : Outcome) :=
  s.J.left.pull (exportOp w R L a b y * unitaryOp (x.wait dt) * unitaryOp (load w l r L h i))

def flight (s : Stored w R L) (h : Path → Test) (dt : ℝ) := reading s h dt 1 1

def fractions (a : Bool → ℝ) := ∀ i, a i ∈ Set.Icc (0:ℝ) 1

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

def replaceSlots (S : Finset Slot) (a u : Slot → ℝ) := fun i => if i ∈ S then u i else a i

def jointAxis (s : Stored w R L) (a b u v : Slot → ℝ) (C : Op x.H) :=
  s.J.left.pull (unitaryOp (displacement w R L a b) * C) * s.J.right.pull (unitaryOp (s.old u v))

/-- Exchange precisely the designated ports and carry the commutant along.
The same pre-swap product state is used at each prefix. -/
def resetCost (s : Stored w R L) (B : ℝ) :=
  ∃ (ρ : State s.H) (U : Finset Slot → Unitary s.H s.H),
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

def GateLimit (w : Field x) (R : Reset l r c) : Prop :=
  ∃ S : ∀ L > (8:ℝ), Stored w R L,
    ∀ L h b, ErrorClass L h b → ∀ T > (0 : ℝ), ∃ B > (0 : ℝ),
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ p,
        let s := S (L n) p
        PrefixCost s (h n) B ∧ ∀ τ : ℝ, |τ| ≤ T → GateAt s (h n) (b n) τ B ε

theorem idealErrors {L : ℕ → ℝ} (h : Tendsto L atTop atTop) : ErrorClass L 0 0 := by
  refine ⟨h, ?_, ⟨0,Fin.elim0,fun _ _ => Submodule.zero_mem _⟩,fun _ => tendsto_const_nhds⟩
  simp

theorem noLoadPhase (l : Layout) (r L : ℝ) (i : Path) (e : Test) :
    phase c.hbar (sigma (L • jointLoad l r i) (momentumPulse e)) = 1 := by
  simp [phase, sigma, flat, jointLoad, momentumPulse]

theorem fullTransfer {B : ℝ} (h : Path → Test) (paid : PrefixCost s h B)
    (i : Path) (k : ℕ) :
    encoding s 1 i (0,0) (s.blank.vec k) =
      s.J.left.pull (unitaryOp (load w l r L 0 i)) (s.blank.vec k) := by
  simpa using paid.2.1.2.1 i (0,0) k

theorem twoWaits (ok : GateLimit w R) {L : ℕ → ℝ} (hl : Tendsto L atTop atTop)
    {T ε : ℝ} (ht : 0 < T) (he : 0 < ε) :
    ∃ B > (0:ℝ), ∀ᶠ n in atTop, ∃ s : Stored w R (L n),
      PrefixCost s 0 B ∧ GateAt s 0 0 T B ε ∧ GateAt s 0 0 (-T) B ε := by
  obtain ⟨S,g⟩ := ok
  obtain ⟨B,hb,k⟩ := g L 0 0 (idealErrors hl) T ht
  refine ⟨B,hb,?_⟩
  filter_upwards [hl.eventually (eventually_gt_atTop 8), k ε he] with n p q
  exact ⟨S (L n) p,(q p).1,(q p).2 T (abs_of_pos ht).le,
    (q p).2 (-T) (by rw [abs_neg,abs_of_pos ht])⟩

end Paths

variable {c : Constants} {x : Realized c}

def Entanglement (w : Field x) (Gm : ℝ) : Prop :=
  MeasuredG w Gm ∧ ∃ b > (0 : ℝ), ∀ l : Paths.Layout,
    Paths.cross l = Paths.distanceCombination l ∧ 0 < Paths.cross l ∧
    big (𝓝[>] 0) (fun r => Paths.delta x l r + 7*Real.pi*Gm*r^4*Paths.cross l) (fun r => r^6) ∧
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Paths.SmallLoads x l r b ∧ Paths.delta x l r < 0 ∧
      Nonempty (Paths.Reset l r c) ∧ (∀ R : Paths.Reset l r c, Paths.GateLimit w R) ∧
      Paths.NoSeparableGain (Paths.witness x l r (Real.pi*c.hbar/|Paths.delta x l r|))

end QG.ScalarModel
