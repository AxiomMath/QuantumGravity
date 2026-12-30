import QG.ScalarModel.BlackHoles.Hawking

/-! Volume IV · Two specified A=8 pulses, a common width, units, mass and entropy
functions, physical frequency split. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {w : Field x}

def baseBump (u : ℝ) := if |u| < 1 then Real.exp (-(1-u^2)⁻¹) else 0
def launchShape (i : Bool) (t : ℝ) :=
  baseBump (4*(t-1/2)) * if i then 1+(t-1/2)/2 else 1
def profile (i : Bool) (v : ℝ) :=
  deriv (launchShape i) v / Real.sqrt (∫ t, iteratedDeriv 2 (launchShape i) t ^ 2)

def outer {P : Shape} {δ : ℝ} {g : Geometry P δ} (D : Surface g) (d : ℝ) :=
  {ρ : ℝ | 0 < ρ ∧ (D.vr ρ).2 = d}
def marginal {P : Shape} {δ : ℝ} {g : Geometry P δ} (D : Surface g) :=
  {ρ : ℝ | 0 < ρ ∧ numerator D true ρ = 0 ∧ numerator D false ρ < 0}

variable {J C δ : ℝ} {P : Shape}
def early (r : Reference P δ J C) (u d B : ℝ) :=
  let η := δ^3
  let τ := u + tortoise d
  let m := r.escape.mf
  m ∈ Set.Ioo (31/32:ℝ) 1 ∧ η/B ≤ 1-m ∧ 1-m ≤ B*η ∧
    ∀ s ∈ ({0,3} : Set ℝ),
      let A := r.evolution.D (τ+s)
      let A' := r.evolution.D (τ+s+1)
      ∃ ρ ρ' q q', IsGreatest (outer A d) ρ ∧ IsGreatest (outer A' d) ρ' ∧
        IsGreatest (marginal A) q ∧ IsGreatest (marginal A') q' ∧
        surfaceMass A ρ - surfaceMass A' ρ' ∈ Set.Icc (η/B) (B*η) ∧
        surfaceMass A' q' - surfaceMass A q ∈ Set.Icc (η/B) (B*η)

structure Pair (J : ℝ) where
  P : Bool → Shape
  shapes : ∀ i, (P i).P = profile i
  d : ℝ
  u : ℝ
  width : ℝ
  C : ℝ
  dates : 8 < d ∧ 0 < u ∧ 0 < C ∧ 0 < width
  ref : ∀ i, Reference (P i) width J C
  calibration : ∀ i, early (ref i) u d C

variable (a : Pair J) (F : Barrier)
def mf (i : Bool) := (a.ref i).escape.mf
def muLaw (i : Bool) (y : ℝ) := ((mf a i)^3-3*alpha F*y)^((1:ℝ)/3)
def sourceEnd (i : Bool) := 200*(mf a i)^3
def extinction (i : Bool) := (mf a i)^3/(3*alpha F)
def atExhaustion (i : Bool) := muLaw a F i (sourceEnd a i)
def sigmaRate (F : Barrier) := (integrated fun j z => boson (occupation F j z)).toReal
def oldEntropy (i : Bool) (y : ℝ) :=
  sigmaRate F/(2*alpha F) * ((mf a i)^2 - muLaw a F i (min y (sourceEnd a i))^2)

def elapsed (x : Realized c) (t : ℝ) := x.wait (c.length*t)
def pulse (w : Field x) (i : Bool) (R : ℝ) := bare (a.ref i) w R 8
def actual (w : Field x) (i : Bool) (R t : ℝ) := elapsed x t (pulse a w i R)
def ordinary (x : Realized c) (v : x.H.E) := x.J.symm v
def measuredEnergy (x : Realized c) (v : x.H.E) := rawMean x.D.energy v / c.mass

def outerBand (R h : ℝ) := h ∈ Set.Icc (R^(-9/8:ℝ)) (R^(-7/8:ℝ))
def frequency (c : Constants) (k : Space3) := c.length * ‖k‖

def diagonal (x : Realized c) (D : Spectrum x.H) (e : ∀ n, Shell n → Spins n → ℝ) :=
  ∀ B, MeasurableSet B → ∀ n v, ∀ᵐ k ∂volume, ∀ j,
    x.F.wave n (D.P B v) k j = if e n k j ∈ B then x.F.wave n v k j else 0

def sectorCharge (c : Constants) (R edge : ℝ) (hard : Bool)
    (n : ℕ) (k : Shell n) (j : Spins n) :=
  ∑ i, let h := frequency c (k i)
       if (if hard then j i = sc ∧ edge < h else outerBand R h) then h else 0

structure Charges (x : Realized c) where
  edge : ℝ
  high : 1 < edge ∧ ∀ k, edge < frequency c k →
    ∀ p : Fin 3 → Space3, k ∈ Set.range p → x.θ.boundary.cut.cut.weight p = 0
  hard : Spectrum x.H
  travelling : ℝ → Spectrum x.H
  H : diagonal x hard (sectorCharge c 1 edge true)
  O : ∀ R > 0, diagonal x (travelling R) (sectorCharge c R edge false)

def applied (A : Spectrum x.H) (t : ℝ) (v y : x.H.E) :=
  Graph A.operator (ordinary x (elapsed x t v)) (ordinary x (elapsed x t y))

def OrdinarySplit (x : Realized c) (R : ℝ) {O Z : Hilbert} (T : Split O Z x.H) :=
  let axes := fun b : Bool => generated {A | ∃ f : Amp, Amplitude f ∧
    (∀ᵐ k ∂volume, (outerBand R (frequency c k) ↔ b) ∨ f k = 0) ∧
      A = unitaryOp (x.F.D f)}
  Set.range T.left.pull = axes true ∧ Set.range T.right.pull = axes false

end BH
end QG.ScalarModel
