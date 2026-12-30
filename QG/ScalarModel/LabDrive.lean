import QG.ScalarModel.LabGates

/-! Volume III · The circle clock at unit speed. Its logarithms act on the whole comparison
oscillator space, with clipped momentum shifts and a compressed periodic derivative. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace Lab
variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}

variable [Fintype ι] {A : OscFrame w ι}

def slotRate (S : ℝ) (a : ℝ × ℝ) (f : ℝ → ℝ) :=
  (∀ k : ℕ, ContDiff ℝ k f) ∧ (∀ t, 0 ≤ f t) ∧
    tsupport f ⊆ {t | |S*t - a.1| < a.2/2} ∧
    (∫ t in (-1:ℝ)..4, f t) = 1

def logGate (D : Ordinary A) (m : Step ι) (K : Op x.H) :=
  IsSelfAdjoint K ∧ ‖K‖ ≤ Real.pi ∧
  ∃ V : Unitary x.H x.H, does D V m ∧ NormedSpace.exp ((-Complex.I) • K) = unitaryOp V ∧
    ∀ v, V v = v → K v = 0

def clip (f : ℝ → ℝ) :=
  Function.Odd f ∧ HasCompactSupport f ∧ (∀ n : ℕ, ContDiff ℝ n f) ∧
    ∃ B > (0:ℝ), ∀ u, |u| ≤ B → f u = u

abbrev Means (ι : Type) := ι → ℝ → ℝ

structure Circle (D : Ordinary A) (S ε : ℝ) (y : Means ι)
    (g : List (Step ι)) (times : List (ℝ × ℝ)) where
  matched : times.length = g.length
  K : Fin g.length → Op x.H
  gates : ∀ i, logGate D (g.get i) (K i)
  rate : Fin g.length → ℝ → ℝ
  smooth : ∀ i, slotRate S (times.get (Fin.cast matched.symm i)) (rate i)
  cutoff : ℝ → ℝ
  clipped : clip cutoff
  B : ℝ → Op x.H
  periodic : Function.Periodic B 16
  regular : (∀ k : ℕ, ContDiff ℝ k B) ∧ ∀ t, IsSelfAdjoint (B t)
  step : ∀ t ∈ Set.Icc (-1:ℝ) 4, B t =
    (∑ i, rate i t • K i) +
    ∑ i, deriv (y i) t • (w.freeΦ (A.p i)).bounded (fun p => ↑(cutoff p))
  Δ : ℝ
  narrow : 0 < Δ ∧ Δ < 1 ∧ ∀ u, 5*Δ*‖deriv B u‖ ≤ ε
  ψ : ℝ → ℂ
  pulse : (∀ k : ℕ, ContDiff ℝ k ψ) ∧
    tsupport ψ ⊆ Set.Ioo (-1-Δ) (-1+Δ) ∧ (∫ u, ‖ψ u‖^2) = 1

abbrev Frequency (r : ℕ) := Fin (2*r+1)
def ω {r : ℕ} (a : Frequency r) := (2*Real.pi/16)*((a.val:ℝ)-r)

variable {D : Ordinary A} {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {l : List (ℝ × ℝ)}
variable (C : Circle D S ε y g l) {r : ℕ}

def Circle.initial (a : Frequency r) :=
  (∫ t in (-8:ℝ)..8, cis (-ω a*t)*C.ψ t)/4

def Circle.weight (r : ℕ) := Real.sqrt (∑ k : Frequency r, ‖C.initial k‖^2)

/-- In the orthonormal basis exp(i ω t)/4 of the circle. -/
def Circle.entry (a b : Frequency r) :=
  (if a = b then ω b • (1 : Op x.H) else 0) +
  (16:ℝ)⁻¹ • (∫ t in (-8:ℝ)..8, cis ((ω b - ω a)*t) • C.B t)

def finitePacket (x : Realized c) (v : x.H.E) :=
  ∃ N : ℕ, x.F.number.P (Set.Iic N) v = v ∧
  ∀ m, ∃ f : Sector m, x.F.wave m v =ᵐ[volume] f ∧
    (∀ i (k : ℕ), ContDiff ℝ k (fun p => f p i)) ∧ HasCompactSupport f ∧
    ∀ p ∈ tsupport f, ∀ i, 0 < ‖p i‖

def excite (x : Realized c) (f : Amp) (v u : x.H.E) :=
  (x.F.wave 0 u =ᵐ[volume] 0) ∧
  ∀ m, ∀ᵐ k : Shell (m+1) ∂volume, ∀ a,
    x.F.wave (m+1) u k a = (Real.sqrt (m+1:ℝ):ℂ)⁻¹ *
      ∑ i : Fin (m+1), f (k i) (a i) * x.F.wave m v (k ∘ i.succAbove) (a ∘ i.succAbove)

theorem oppositeFrequency (r : ℕ) :
    ω (r := r) (Fin.last (2*r)) = -ω (r := r) 0 := by
  simp [ω]
  ring

end Lab

end QG.ScalarModel
