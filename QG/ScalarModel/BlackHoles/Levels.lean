import QG.ScalarModel.BlackHoles.Page

/-! Volume V · Exact dimensions, mesh, rounding down at a tie, and termination independent
of the measured path. -/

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
namespace Driven

def nearest (t : ℝ) : ℕ := ⌈t-1/2⌉₊
def dim (l ω : ℝ) (s : ℕ) := ⌊Real.exp (l*((s:ℝ)*ω)^2)⌋₊
def loan (ζ R : ℝ) := R^(2*ζ)
def loadTime (R : ℝ) := 120*R^3

def completeLines (L : Finset ModeIndex) :=
  monopole ∈ L ∧ ∀ j ∈ L, ∀ k : ModeIndex, j.degree = k.degree →
    (j.type = k.type ∨ (j.type ≠ .scalar ∧ k.type ≠ .scalar)) → k ∈ L

structure Mesh where
  list : Finset ModeIndex
  δ : ℝ
  ζ : ℝ
  θ : ℝ
  v : ℝ
  rate : ℝ
  positive : completeLines list ∧ 0 < δ ∧ ζ ∈ Set.Ioo (0:ℝ) (1/16) ∧
    θ ∈ Set.Ioo (0:ℝ) 1 ∧ v ∈ Set.Ioo (3/4:ℝ) 1 ∧ rate ∈ Set.Ioo (0:ℝ) (4*Real.pi)

def refines (d : ℕ → Mesh) :=
  (∀ i, ∀ᶠ n in atTop, i ∈ (d n).list) ∧
  Tendsto (fun n => (d n).δ) atTop (𝓝 0) ∧ Tendsto (fun n => (d n).ζ) atTop (𝓝 0) ∧
  Tendsto (fun n => (d n).θ) atTop (𝓝 0) ∧ Tendsto (fun n => (d n).v) atTop (𝓝 1) ∧
  Monotone (fun n => (d n).rate) ∧ Tendsto (fun n => (d n).rate) atTop (𝓝 (4*Real.pi))

variable (d : Mesh)
def τ₀ := 2*Real.pi/(d.v*d.δ)
def bandwidth (R : ℝ) := (Real.log R)^2/R
def jMax (R : ℝ) := ⌊(Real.log R)^2/d.δ⌋₊
def gap (R : ℝ) := d.δ/R
def massLevel (R : ℝ) (s : ℕ) := s*gap d R
def D (R : ℝ) := dim d.rate (gap d R)
def boost (R : ℝ) (s : ℕ) := if massLevel d R s ≤ loan d.ζ R then loan d.ζ R else 0
def raised (R : ℝ) (s : ℕ) := massLevel d R s + boost d R s
def startLevel (B : BH.System w f J F) (i : Bool) (R : ℝ) :=
  nearest (means B i R (loadTime R)/gap d R)
def oldDate (d : Mesh) (R : ℝ) (m : ℕ) := loadTime R + 3 + m * τ₀ d * R
def nThermal (F : Barrier) (x : ℝ) (i : ModeIndex) (j : ℕ) :=
  let k := (j+1:ℝ)*d.δ
  Γ F i.type i.degree (x*k)/(Real.exp (2*d.rate*x*k)-1)
def drift (F : Barrier) (x : ℝ) :=
  (∑ i ∈ d.list, ∑' j : ℕ, ((j:ℝ)+1)*d.δ*nThermal d F x i j)/τ₀ d
def production (F : Barrier) (x : ℝ) :=
  (∑ i ∈ d.list, ∑' j : ℕ, boson (nThermal d F x i j))/τ₀ d

structure Schedule (F : Barrier) (d : Mesh) (R : ℝ) (s₀ : ℕ) where
  rounds : ℕ
  slots : ℕ
  nonempty : 0 < slots
  line : Fin slots → ModeIndex
  j : Fin slots → ℕ
  whole : Set.BijOn (fun i => (line i,j i)) Set.univ
    ((d.list : Set ModeIndex) ×ˢ Set.Icc 1 (jMax d R))
  ordered : Monotone j
  flow : ℝ → ℝ
  endDate : ℝ
  solution : 120 < endDate ∧ flow 120 = massLevel d R s₀/R ∧ flow endDate = d.θ ∧
    ∀ t ∈ Set.Icc 120 endDate, d.θ ≤ flow t ∧
      HasDerivWithinAt flow (-drift d F (flow t)) (Set.Icc 120 endDate) t
  floorRounds : ⌈(endDate-120)*R^2/τ₀ d⌉₊ ≤ rounds
  modulus : ℕ
  layers : ∃ k : ℕ, modulus = 2^k ∧ 32*(1+s₀)*D d R s₀^2 < modulus ∧
    modulus ≤ 64*(1+s₀)*D d R s₀^2

variable {d} {s₀ : ℕ} (t : Schedule F d R s₀)
abbrev Schedule.Port := Fin (t.slots*t.rounds)
def Schedule.index (u : t.Port) : Fin t.slots :=
  ⟨u.val%t.slots,Nat.mod_lt _ t.nonempty⟩
def Schedule.lineAt (u : t.Port) := t.line (t.index u)
def Schedule.freq (u : t.Port) := t.j (t.index u)
def Schedule.date (u : t.Port) :=
  loadTime R + 3 + (u.val+1:ℝ)*τ₀ d*R/t.slots
def Schedule.duration (s : Schedule F d R s₀) :=
  s.rounds*τ₀ d/R^2-(s.endDate-120)

abbrev Draw := t.Port → ((Fin 3 → Fin 4 → Fin t.modulus) × Fin (s₀+1))
abbrev Level (d : Mesh) (R : ℝ) (s : ℕ) := Dits (D d R s)
def wordCost := t.slots*t.rounds*(12*⌈log2 t.modulus⌉₊+⌈log2 (s₀+1:ℝ)⌉₊)

theorem zeroLevel (d : Mesh) (R : ℝ) : D d R 0 = 1 := by
  simp [D, dim]
end Driven

end BH
end QG.ScalarModel
