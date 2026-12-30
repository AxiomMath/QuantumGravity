import QG.ScalarModel.BlackHoles.Visit

/-! Volume V · Slot-zero contact on Fock space, free shift, strong exit and periodic
interpolation with the last slot still coherent. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}
variable {J : ℝ} {a : Pair J} {F : Barrier} {f : Factors x}
variable {B : BH.System w f J F} {i : Bool} {R κ : ℝ}

open RecordTape Page
namespace IdleLaw

variable {s : Setting} {d : Mesh s} {g : Gates F d}
def wave (c : Constants) (H : Harmonics) (d : Mesh s) (i : Bin) (n : ℤ) :=
  dilate c.length (mode H i.1 (port d i.2 n))

def center (s : Setting) (k : ℝ) :=
  mass s ⌊k/spacing s+1/2⌋₊
def insertions (c : Constants) (H : Harmonics) (d : Mesh s) (f : Amp) (ν : Word) :=
  ν.prod fun i n => pairAmp (wave c H d i 0) f ^ n / Real.sqrt n.factorial

structure Walk (x : Realized c) (H : Harmonics) (g : Gates F d) where
  K : Hilbert
  body : ∀ m : ℕ, Fin (dimension d m) → Iso x.H K
  empty : Iso x.H K
  ground : ∀ j, body 0 j = empty
  separate : ∀ m n (j : Fin (dimension d m)) (k : Fin (dimension d n)), (m,j.val) ≠ (n,k.val) →
    ∀ v u, ⟪body m j v,body n k u⟫_ℂ = 0
  dense : Dense (Submodule.span ℂ (⋃ m, ⋃ j, Set.range (body m j)) : Set K.E)
  slot : QG.ScalarModel.Columns x.H {ν : Word // ∀ k ∈ ν.support, 0 < k.2}
  allocation : ∀ ν f, Amplitude f → ∀ v, ⟪slot.V ν v, x.F.expVec f⟫_ℂ =
    insertions c H d f ν.val * ⟪slot.V ⟨0,by simp⟩ v,x.F.expVec f⟫_ℂ
  C : Unitary K K
  matrix : ∀ m n j k ν α v u,
    ⟪body m j (slot.V ν v),C (body n k (slot.V α u))⟫_ℂ =
      g.C (m,j.val,ν.val) (n,k.val,α.val)*⟪v,u⟫_ℂ
  S : Unitary x.H x.H
  step : ∀ f, Amplitude f → S (x.F.expVec f) = x.F.expVec (fun k =>
    let h := frequency c k
    cis (-period d*(h-center s h)) • f k)
  Sfull : Unitary K K
  free : ∀ m j v, Sfull (body m j v) = body m j (S v)
  U : Unitary K K
  visit : ∀ v, U v = Sfull (C v)
  out : Unitary K x.H
  exitWave : ∀ v, Tendsto (fun n : ℕ =>
    S.symm^[n] (empty.toContinuousLinearMap.adjoint (U^[n] v))) atTop (𝓝 (out v))
  energy : Spectrum K
  grid : ∀ m j f, Amplitude f → ∀ t,
    energy.bounded (forward 1 t) (body m j (x.F.expVec f)) =
      forward 1 t (mass s m) • body m j
        (x.F.expVec fun k => forward 1 t (center s (frequency c k)) • f k)
  circle : Spectrum K
  spectral : circle.P (Set.Ico 0 (2*Real.pi)) = 1 ∧ circle.bounded cis = unitaryOp U
  emitted : Spectrum x.H
  dispersed : emitted.P (Set.Ico 0 (2*Real.pi)) = 1 ∧ emitted.bounded cis = unitaryOp S

def turn (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Real.cos α,-Real.sin α; Real.sin α,Real.cos α]

def fractional (χ : ℝ → ℝ) (l u : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if u ≤ Real.pi/2 then cis (l*u) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  else if 3*Real.pi/2 ≤ u then
    cis (l*(u-2*Real.pi)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  else
    let Q := turn (Real.pi*χ u/2)
    Q * Matrix.diagonal ![cis (l*u),cis (l*(u-2*Real.pi))] * Q.transpose

def lastTurn (χ : ℝ → ℝ) (l u : ℝ) : Matrix (Fin 3) (Fin 2) ℂ :=
  let v := fun i => fractional χ l u i 0
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![v 0,-conj (v 1); v 1,conj (v 0)]
  let B : Matrix (Fin 3) (Fin 2) ℂ :=
    !![1,0; 0,conj (fractional χ (2*l) u 0 0); 0,conj (fractional χ (2*l) u 1 0)]
  B*A.conjTranspose

variable {H : Harmonics} (Y : Walk x H g)
def turnComponent (χ : ℝ → ℝ) (t : ℝ) (i : Fin 2) :=
  Y.circle.bounded (fun u => fractional χ (t/period d) u i 0)
def ongoing (χ : ℝ → ℝ) (t : ℝ) (i : Fin 2) (v : Y.K.E) :=
  (1-projector Y.empty) (Y.energy.bounded (forward 1 t) (turnComponent Y χ t i v))
def lastSector (χ : ℝ → ℝ) (t : ℝ) (i : Fin 3) (v : Y.K.E) :=
  ∑ j : Fin 2, Y.emitted.bounded (fun u => lastTurn χ (t/period d) u i j)
    (Y.empty.toContinuousLinearMap.adjoint (turnComponent Y χ t j v))
end IdleLaw

end BH
end QG.ScalarModel
