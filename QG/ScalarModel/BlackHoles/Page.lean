import QG.ScalarModel.BlackHoles.Receipt

/-! Volume V · One final tape for all cuts. Aggregate peak and reference tests are taken
before optimizing the decoder. -/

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

open RecordTape
namespace Page

variable (a : Pair J) (F : Barrier) (i : Bool)
def z (y : ℝ) := (max ((mf a i)^3-3*alpha F*y) 0)^((1:ℝ)/3)
def h (y : ℝ) := sigmaRate F/(2*alpha F) * ((mf a i)^2-z a F i y^2)
def capacity (y : ℝ) := 4*Real.pi*z a F i y^2
def curve (y : ℝ) := min (h a F i y) (capacity a F i y)
def fraction (F : Barrier) := sigmaRate F/(sigmaRate F+8*Real.pi*alpha F)
def pageDate := extinction a F i * (1-fraction F^(3/2:ℝ))

variable {P : Tape} {K : Hilbert}
def withReference (Φ : Pull Qubit K) (r δ : ℝ) :=
  ∃ (Y Z : Hilbert) (J : Split Qubit Qubit Y) (D : Split K Qubit Z)
    (ρ : State Y) (Λ : Channel Y Z) (σ : State Z) (m : ℝ),
    BellState J ρ ∧ ProductAction J D Φ (identityOp Qubit) Λ.pull ∧
      Reduced Λ.pull ρ σ ∧ InformationRead D σ m ∧ |m-r| ≤ δ

def peakRead (Φ : Pull Qubit K) (p ε : ℝ) :=
  |bellChance Φ Set.univ-(1+3*p)/4| ≤ ε ∧
    |bestError Φ Set.univ-3*(1-p)/2| ≤ ε ∧ withReference Φ (2*p*Real.log 2) ε

def peak (d : Marginals P) (τ : State P.H) (last y δ : ℝ) :=
  y ∈ insert 0 (Set.range P.time) ∧ y ∈ Set.Icc 0 last ∧
  ∃ m, d.size τ (P.through y) m ∧
    ∀ t ∈ Set.Icc 0 last, ∃ n, d.size τ (P.through t) n ∧ n ≤ m+δ

structure Readout (P : Tape) where
  d : Marginals P
  record : Channel Letters P.H
  qubit : Iso Qubit Letters
  basis : ∀ j, qubit (ket j) = ket j.succ
  blank : State P.H
  last : ℝ
  latest : 0 < last ∧ ∀ j, P.time j ∈ Set.Icc 0 last

variable (Y : Readout P)
def Readout.bit (y : ℝ) := isometry Y.qubit ∘ Y.record.pull ∘ Y.d.past y
def allCuts (R ε : ℝ) :=
  |Y.last-extinction a F i| ≤ ε ∧
  ∀ ρ : State Letters, ∃ τ, Reduced Y.record.pull ρ τ ∧
    ∀ y ∈ Set.Icc 0 Y.last, ∃ s t,
      Y.d.size τ (P.through y) s ∧ Y.d.size Y.blank (P.through y) t ∧
      |s/R^2-curve a F i y| ≤ ε ∧ |(s-t)/R^2-curve a F i y| ≤ ε

def decoded (early late γ ε : ℝ) :=
  ∀ y ∈ Set.Icc 0 Y.last,
    (γ ≤ capacity a F i y-h a F i y →
      PrivateLE (Y.bit y) early ∧ withReference (Y.bit y) 0 ε) ∧
    (γ ≤ h a F i y-capacity a F i y →
      CanDecode (Y.bit y) late ∧ withReference (Y.bit y) (2*Real.log 2) ε)

def maximum (R ε ξ : ℝ) :=
  h a F i (pageDate a F i) = capacity a F i (pageDate a F i) ∧
  ∀ ρ : State Letters, ∃ τ, Reduced Y.record.pull ρ τ ∧
    (∃ y, peak Y.d τ Y.last y 0) ∧
    ∀ y, peak Y.d τ Y.last y (ξ*R) →
      |y-pageDate a F i| ≤ ε ∧ peakRead (Y.bit y) (fraction F) ε

def finalEntropy (δ : ℝ) :=
  ∀ ρ : State Letters, ∃ τ u v, Reduced Y.record.pull ρ τ ∧
    EntropyRead ρ u ∧ EntropyRead τ v ∧ |u-v| ≤ δ

def pageTests (R ε ξ d γ δ : ℝ) :=
  allCuts a F i Y R ε ∧ decoded a F i Y (R^(-1+ε)) (R^(-d+ε)) γ ε ∧
    maximum a F i Y R ε ξ ∧ finalEntropy Y δ

theorem commonState (R ε : ℝ) (ok : allCuts a F i Y R ε)
    (ρ : State Letters) (u v : ℝ) (hu : u ∈ Set.Icc 0 Y.last) (hv : v ∈ Set.Icc 0 Y.last) :
    ∃ τ, Reduced Y.record.pull ρ τ ∧
      (∃ s, Y.d.size τ (P.through u) s) ∧ ∃ t, Y.d.size τ (P.through v) t := by
  obtain ⟨τ, ht, all⟩ := ok.2 ρ
  obtain ⟨s, _, hs, _⟩ := all u hu
  obtain ⟨t, _, ht', _⟩ := all v hv
  exact ⟨τ, ht, ⟨_,hs⟩, _,ht'⟩
end Page

end BH
end QG.ScalarModel
