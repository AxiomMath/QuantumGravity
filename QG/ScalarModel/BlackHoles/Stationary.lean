import QG.ScalarModel.BlackHoles.Debit

/-! Volume V · Fixed lists, clipped stopped price, one setting through every visit, and the
oscillator allocation. -/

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

abbrev Bin := ModeIndex × ℕ
abbrev Word := Bin →₀ ℕ
abbrev Setting := ℕ × ℝ × ℝ
def key (l : Tag) : Setting := (l.1,total l,l.2.2.1)
def tag (s : Setting) : Tag := (s.1,s.2.1,s.2.2,0,0,true,true)
def opens (s : Setting) := M (tag s)*(last (tag s)+r s.1^(3/2:ℝ))
def reserve (s : Setting) := s.2.1/Real.sqrt (Real.log s.2.1)
def stopped (B : BH.System w f J F) (s : Setting) :=
  let l := tag s
  if h : valid B.clock.s l then
    let A := B.wave.value l h
    total l*prompt l + (∫ v in (0:ℝ)..last l,
      accepted (B.designs.design l.1) (ρ A.h v))/M l
  else 0

def activeKey (B : BH.System w f J F) (s : Setting) :=
  valid B.clock.s (tag s) ∧ s.2.1 ∈ Set.Icc (0.45*r s.1) (2.1*r s.1) ∧
    s.2.2 ≤ 1/16 ∧ stopped B s ∈ Set.Ico 0 (s.2.1/4) ∧
    (∃ n : ℤ, s.2.1 = n*weight B.clock.s s.1) ∧
      ∃ m : ℕ, s.2.2 = m*B.clock.s.ζ s.1

def index (ν : Word) := ν.sum fun j a => j.2*a
def part (ν : Word) (a : Finset Bin) := ν.support ⊆ a
def length₂ (s : Setting) := Real.log s.2.1 ^ 2
def spacing (s : Setting) := 2*Real.pi/(s.2.1*length₂ s)
def mass (s : Setting) (j : ℕ) := j * spacing s
def threshold (s : Setting) := r s.1^(9/10:ℝ)

structure Mesh (s : Setting) where
  list : Finset ModeIndex
  low : ℝ
  high : ℝ
  x₀ : ℝ
  rate : ℝ
  ε : ℝ
  C : ℝ
  A : ℝ
  partner : ℝ
  allowed : Driven.completeLines list ∧ 0 < low ∧ low < high ∧ x₀ ∈ Set.Ioo 0 (1/2) ∧
    rate ∈ Set.Ioo 0 (4*Real.pi) ∧ ε ∈ Set.Ioo 0 (1/4) ∧ 1 < C ∧ 8*Real.pi+2 < A ∧
    0 < partner ∧ partner ≤ C*r s.1^(2/5:ℝ)
  port : ℝ → ℝ
  profile : (∀ j : ℕ, ContDiff ℝ j port) ∧ Function.Even port ∧
    tsupport port ⊆ Set.Ioo (-(1+ε)/2) ((1+ε)/2) ∧
    ∀ t, HasSum (fun i : ℤ => port (t+i)^2) 1

variable {s : Setting} (d : Mesh s)
def entry (B : BH.System w f J F) :=
  Driven.nearest ((s.2.1-stopped B s-d.partner-reserve s)/spacing s)
def dimension := Driven.dim d.rate (spacing s)
def period := (1+d.ε)*s.2.1*length₂ s
def port (j : ℕ) (n : ℤ) : Wave :=
  let γ := 2*Real.pi/period d
  fun h => d.port ((h-mass s j)/γ)/Real.sqrt γ * cis (-(n:ℝ)*period d*(h-mass s j))

def terminalSize := 2*⌈d.A*d.C^2*Real.log s.2.1/2⌉₊
def main (j : ℕ) := d.x₀*s.2.1 ≤ mass s j ∧ mass s j ≤ 2*s.2.1
def lowRange (j : ℕ) := d.C*Real.sqrt (length₂ s) < mass s j ∧ mass s j < d.x₀*s.2.1
def boundary (j : ℕ) := mass s j ∈ Set.Icc
  (0.9*d.C*Real.sqrt (length₂ s)) (d.C*Real.sqrt (length₂ s))
def listed (m : ℕ) (u : Bin) :=
  0 < u.2 ∧ if main d m then
    u.1 ∈ d.list ∧ s.2.1*mass s u.2 ∈ Set.Icc d.low d.high
  else lowRange d m ∧ u.1 = monopole ∧ ∃ n : ℕ,
    let y := n*2*Real.pi/length₂ s
    y ∈ Set.Icc (0.1:ℝ) 0.2 ∧ Driven.nearest (y/(mass s m*spacing s)) = u.2

def residual (I : Finset Bin) (j : ℕ) :=
  ⌊∫ u in Set.Ioi (0:ℝ), Real.exp (u*mass s j-u^2/(4*d.rate))/Real.sqrt (4*Real.pi*d.rate) *
      ∏ k ∈ I, (1-Real.exp (-u*mass s k.2))⌋₊

def terminal (m : ℕ) (ν : Word) :=
  let n := terminalSize d/2
  index ν = m ∧ ∃ a b : Fin n → ℕ,
    (∀ i, ((a i+b i:ℕ):ℝ) ∈ Set.Icc (⌊(m:ℝ)/n⌋:ℝ) (⌈(m:ℝ)/n⌉:ℝ) ∧
      (a i:ℝ)/(a i+b i:ℕ) ∈ Set.Icc 0.4 0.45) ∧
    ν = ∑ i, (Finsupp.single (monopole,a i) 1 + Finsupp.single (monopole,b i) 1)

def allTrigger (F : Barrier) (m : ℕ) (ν : Word) (s : Setting) :=
  ν.prod fun i n => Γ F i.1.type i.1.degree (mass s m * mass s i.2)^n
end IdleLaw

end BH
end QG.ScalarModel
