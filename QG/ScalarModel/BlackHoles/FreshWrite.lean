import QG.ScalarModel.BlackHoles.Train

/-! Volume IV · Fresh doublet swap, independent spent bit, actual last-unit receiver and
its energy changes. -/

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

def orderDoublet (p : Fin 2 → ℕ) :=
  let m := p 0 + p 1
  if m = 1 then p 1 else if m = 0 then 2 else m*(m+1)/2 + p 0

variable {L : Strip B} (A : Columns L i R κ)
structure FreshWrite (A : Columns L i R κ) where
  input : Hilbert
  source : Split Letters Qubit input
  output : Hilbert
  spent : Split x.H Qubit output
  swap : Unitary output output
  action : ∀ (n : Fin 5 → ℕ) j, ∃ (m : Fin 5 → ℕ) (a : Fin 2),
    (∀ l, l ∉ Set.range A.rails → m l = n l) ∧
    let k := orderDoublet (n ∘ A.rails)
    orderDoublet (m ∘ A.rails) = 2*(k/2) + (j : Fin 2).val ∧ (a : Fin 2).val = k%2 ∧
    ∀ v, swap (spent.pair (A.physical.V n v) (ket j)) = spent.pair (A.physical.V m v) (ket a)
  zero : Iso input output
  preparation : ∀ v u, zero (source.pair v u) =
    spent.pair (A.atTime (trappedTime B i R) v) u
  localSwap : unitaryOp swap ∈ generated ((spent.left.pull '' A.algebra) ∪ Set.range spent.right.pull)

variable {A} (W : FreshWrite A)
def FreshWrite.before := isometry W.zero ∘ W.spent.left.pull
def FreshWrite.after := isometry W.zero ∘ pullOp W.swap ∘ W.spent.left.pull
def FreshWrite.reached (t : ℝ) :=
  W.after ∘ pullOp (elapsed x (t-trappedTime B i R))

def energyChange {H : Hilbert} (x : Realized c) (Φ Ψ : Pull H x.H) (δ : ℝ) :=
  ∀ ρ, ∃ σ τ, Reduced Φ ρ σ ∧ Reduced Ψ ρ τ ∧
    σ.mean x.D.energy < ⊤ ∧ τ.mean x.D.energy < ⊤ ∧
    |stateMean σ x.D.energy-stateMean τ x.D.energy| ≤ δ*c.mass

def fixedPrior (ρ : State Letters) (Φ : Pull Qubit W.input) :=
  IsChannel Φ ∧ ∀ X Z, Φ (W.source.left.pull X * W.source.right.pull Z) = ρ.read X • Z

structure InternalRead (W : FreshWrite A) (b : Radius) (t : ℝ) where
  apparatus : Apparatus x
  blank : State apparatus.equipment
  fresh : Pull x.H apparatus.H
  initiate : Fresh apparatus.split blank fresh
  control : Op apparatus.H
  locality : control ∈ apparatus.lab (inside x (within B b i R t))
  positive : IsSelfAdjoint control ∧ ‖control‖ ≤ Real.pi ∧ ∀ v, 0 ≤ (ev v control).re
  shape : ℝ → ℝ
  bump : smoothDensity shape 0 1
  U : ℝ → Unitary apparatus.H apparatus.H
  actual : Evolved apparatus (fun s => (c.mass*shape (s/c.length)) • control) 0 c.length U
  decoder : Channel apparatus.equipment Qubit

variable {b : Radius} {t : ℝ} {W} (D : InternalRead W b t)
def InternalRead.on (u : ℝ) := W.reached (t-1) ∘ D.fresh ∘ pullOp (D.U (u*c.length))
def InternalRead.result := D.on 1 ∘ D.apparatus.split.right.pull ∘ D.decoder.pull
def InternalRead.work (ρ : State W.input) :=
  ∫ u in (0:ℝ)..1, |deriv D.shape u * (ρ.read (D.on u D.control)).re|

def newBitTests (δ δ' p C : ℝ) :=
  ErrorLE D.result W.source.right.pull δ ∧
  energyChange x (W.reached t) (D.on 1 ∘ D.apparatus.split.left.pull) p ∧
  (∀ ρ, D.work ρ ≤ C) ∧
  ∀ ρ, ∃ Φ, fixedPrior W ρ Φ ∧
    (∃ V : Unitary Qubit Qubit, ErrorLE (Φ ∘ D.result ∘ pullOp V) (identityOp Qubit) δ') ∧
    privateScore (Φ ∘ W.reached t) (outside x (within B b i R t)) δ

def FreshTests (A : Occupation B) (b : Radius) :=
  ∃ C > (0:ℝ), ∀ᶠ k in atTop, ∀ i, ∀ gap ∈ Set.Ioo (0:ℝ) (sourceEnd B.pair i),
    ∀ ε > (0:ℝ), ∀ q > (0:ℝ), ∀ᶠ R in atTop,
      ∃ P : Columns A.strip i R k, ∃ W : FreshWrite P,
        energyChange x W.before W.after (R^(-1+ε)) ∧
        ∀ t ∈ preopen B i R gap, ∃ D : InternalRead W b t,
          newBitTests D (R^(-1+ε)) (R^(-2+ε)) (R^(-q)) C

def entropyCalibration (F : Barrier) :=
  integrated (fun j z => boson (occupation F j z)) < ⊤ ∧ |sigmaRate F-0.00359713449| ≤ 9e-12

end BH

end QG.ScalarModel
