import QG.ScalarModel.BlackHoles.LabelLaw

/-! Volume V · Level supports, physical price and last step projections on honest Fock
sectors. -/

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
variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
variable {T : Table B} (D : Placement Y T) {A : Occupation B} {h : R ≥ A.first}

variable {s : Setting} (P : Opening B s)
def bodyPrice (m : ℕ) := mass s m + if threshold s < mass s m then P.d.partner else 0

def incomingShell (p : Body.Calibration b) (s : Setting) (m τ C : ℝ)
    (n : ℕ) (k : Shell n) (σ : Spins n) :=
  let H := Finset.univ.filter fun j => frequency c (k j) ∈ Body.hardBand m
  let E := ∑ i ∈ H, frequency c (k i)
  let a := sInf {a : ℝ | ∃ n : ℕ, a = (n:ℝ)^4 ∧ ∀ j : ℕ, |a-m| ≤ |(j:ℝ)^4-m|}
  let C₀ := Body.bandSum c k (Body.filling a)
  let l := Finset.univ.filter fun j =>
    frequency c (k j) ∈ Set.Icc (r s.1^(2/5:ℝ)/C) (C*r s.1^(2/5:ℝ))
  H.card = 8 ∧ (∀ j ∈ H ∪ l, σ j = sc) ∧ l.card ∈ ({6,7} : Set ℕ) ∧
    |E-m| + ‖c.length • ∑ j ∈ H, k j‖ ≤ C*m^(-1+τ) ∧
    ‖Body.momentum c k‖ + |C₀ - (m/Body.kappa p true)^(8/3:ℝ)/a| ≤ C*m^(-1+2*τ)

def smallBody (s : Setting) (n : ℕ) (k : Shell n) (σ : Spins n) :=
  n = 2 ∧ (∀ j, σ j ≠ sc) ∧ ∀ a ∈ ({1,2} : Set ℝ), ∃ j,
    frequency c (k j)/r s.1^(1/5:ℝ) ∈ Set.Ioo a (a+0.1)

structure Bodies (p : Body.Calibration b) (P : Opening B s) where
  C : ℝ
  τ : ℝ
  range : 1 < C ∧ τ ∈ Set.Ioc 0 (1/2048)
  axis : ∀ m, Fin (dimension P.d m) → x.H.E
  basis : ∀ m n j k, ⟪axis m j, axis n k⟫_ℂ = if (m,j.val)=(n,k.val) then 1 else 0
  empty : ∀ j, axis 0 j = x.o
  support : ∀ m > 0, ∀ j n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (axis m j) k σ ≠ 0 →
    if threshold s < mass s m then incomingShell (c := c) p s (mass s m) τ C n k σ
    else smallBody (c := c) s n k σ
  singlet : ∀ m j, mass s m ≤ threshold s → Body.singlet x (axis m j)

def phaseShell (b d : ℝ) := cis (b*d^2/2)

def terminalList (P : Opening B s) (a : ℕ) (v : x.H.E) :=
  ∃ m ν, boundary P.d m ∧ terminal P.d m ν ∧
    ∀ i ∈ ν.support, (∀ t f, Amplitude f →
      let w := wave c B.H P.d i (-(a:ℤ))
      ⟪v,x.F.expVec (f + ((cis t-1)*pairAmp w f) • w)⟫_ℂ =
        cis (t*ν i) * ⟪v,x.F.expVec f⟫_ℂ)

structure Exit (P : Opening B s) where
  Z : Option ℕ → Op x.H
  resolve : (∀ i, Body.project (Z i)) ∧ Pairwise (fun i j => Z i*Z j = 0) ∧
    ∀ v, HasSum (fun i => Z i v) v
  dates : ∀ a : ℕ, (r s.1)^3 < (a:ℝ) → Z (some a) = 0
  decode : ∀ a : ℕ, (a:ℝ) ≤ (r s.1)^3 → ∀ v, Z (some a) v = v →
    v ∈ closure (Submodule.span ℂ {v | terminalList P a v} : Set x.H.E)
  success : ∀ j,
    let v := P.walk.out (P.walk.body P.initial j x.o)
    ‖Z none v‖ ≤ r s.1^(-Real.log (Real.log (r s.1)))

inductive Slot where
  | resident (axis : Fin 2) (level label : ℕ)
  | departed (axis : Fin 3) (slot : Option ℕ)

def Slot.amount : Slot → ℕ
  | .resident _ m _ => m
  | .departed _ _ => 0

def moving (E : Exit P) (j : Slot) (b : ℝ) (v : P.walk.K.E) :=
  match j with
  | .resident a m k =>
    if h : 0 < m ∧ k < dimension P.d m then
      (P.walk.body m ⟨k,h.2⟩).toContinuousLinearMap.adjoint (ongoing P.walk P.turn b a v)
    else 0
  | .departed a z => x.F.free (c.length*b) (E.Z z (lastSector P.walk P.turn b a v))

def joinBody (W : Bodies p P) (z : Slot) (v y : x.H.E) :=
  match z with
  | .resident _ m k => if h : k < dimension P.d m then
      ∀ f, Amplitude f → ⟪x.F.expVec f,y⟫_ℂ =
        ⟪x.F.expVec f,W.axis m ⟨k,h⟩⟫_ℂ * ⟪x.F.expVec f,v⟫_ℂ
    else y = 0
  | .departed _ _ => y = v

end IdleLaw

end BH
end QG.ScalarModel
