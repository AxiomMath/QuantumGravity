import QG.ScalarModel.LabPilots

/-! Volume III · Clock fit. Forty disjoint high shells, partial Fourier transform in the
labelled legs and the internal frame. The axis signs belong to the incident packets. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace Lab
variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}

abbrev Forty := Fin 40 → Space3

def side (i : Fin 40) : ℝ := if i.val % 4 = 0 ∨ i.val % 4 = 3 then 1 else -1

def centres (i : Fin 40) := if i = 1 then axis 0 else if i = 2 then axis 1 else 0

def bandSlot (j : ℕ) (i : Fin 40) := (100+(i.val:ℝ))*carrier j

def highSupport (c : Constants) (j : ℕ) (k : Forty) :=
  ∀ i, |c.length*‖k i‖ - bandSlot j i| < (j:ℝ)^(-3:ℤ)

def multiplier (c : Constants) (j : ℕ) {m : ℕ} (k : Shell m) (a : Spins m) :=
  ∃ b : Fin 40 ↪ Fin m, highSupport c j (k ∘ b) ∧ (∀ l, a (b l) = sc) ∧
    (∀ i, i ∉ Set.range b → c.length*‖k i‖ < 1) ∧
    (∑ i, if i ∉ Set.range b then c.length*‖k i‖ else 0) ≤ 1 ∧
    m ≤ j^2+40 ∧ ‖(freeTotal c.hbar k).2‖ ≤ c.mass

/-- The first forty coordinates, in shell order. The square of the
normalization counts injections of 40 distinct labels into 40+m legs. -/
def splitHigh (x : Realized c) (j : ℕ) (u : x.H.E) (p : Forty) (m : ℕ) : Sector m :=
  fun k a => if highSupport c j p then
    Real.sqrt (((40+m).factorial:ℝ) / m.factorial) *
      x.F.wave (40+m) u (Fin.append p k) (Fin.append (fun _ : Fin 40 => sc) a)
    else 0

def positionRow (c : Constants) (S : ℝ) (p X : Forty) : ℂ :=
  ((S*c.length/(2*Real.pi))^60:ℝ) * cis (S*c.length * ∑ i, ⟪p i,X i⟫_ℝ)

structure Labels (x : Realized c) (j : ℕ) where
  U : Op x.H
  selects : ∀ m v, ∀ᵐ k ∂volume, ∀ a,
    x.F.wave m (U v) k a = if multiplier c j k a then x.F.wave m v k a else 0
  momentum : x.H.E → Forty → x.H.E
  reads : ∀ v, Integrable (momentum v) ∧ MemLp (momentum v) 2 volume ∧
    ∀ m, ∀ᵐ p ∂volume, x.F.wave m (momentum v p) =ᵐ[volume] splitHigh x j (U v) p m

variable {j : ℕ} (D : Labels x j)

def Labels.atFrame (v : x.H.E) (X : Forty) :=
  ∫ p, positionRow c (physicalS j) p X • D.momentum v p

def edge (X : Forty) (b : Bool) := X (if b then 2 else 1) - X 0

def gram (X : Forty) : Fin 3 → ℝ :=
  ![‖edge X false‖^2, ‖edge X true‖^2, ⟪edge X false,edge X true⟫_ℝ]

def determinant (t : Fin 3 → ℝ) := t 0*t 1-(t 2)^2

structure Triangle where
  ζ : (Fin 3 → ℝ) → ℝ
  smooth : (∀ n : ℕ, ContDiff ℝ n ζ) ∧ ∀ t, ζ t ∈ Set.Icc 0 1
  cutoff : (∀ᶠ t in 𝓝 ![1,1,0], ζ t = 1) ∧ ∃ ε > (0:ℝ), ∃ C : ℝ, ∀ X,
    determinant (gram X) ≤ ε ∨ C ≤ (gram X) 0 + (gram X) 1 → ζ (gram X) = 0
  pose : Forty → Lorentz
  stationary : ∀ X, (pose X).L (1,0) = (1,0)
  axes : ∀ X, 0 < determinant (gram X) →
    let u := ‖edge X false‖⁻¹ • edge X false
    let v := edge X true - ⟪u,edge X true⟫_ℝ • u
    (pose X).L (0,axis 0) = (0,u) ∧ (pose X).L (0,axis 1) = (0,‖v‖⁻¹ • v)

def shiftOrigin (x : Realized c) (S : ℝ) (p : Space3) :=
  x.F.charge.bounded (character c.hbar (0,(S*c.length) • p))

def moved (x : Realized c) (B : Triangle) (S : ℝ) (X : Forty) :=
  shiftOrigin x S (X 0) * unitaryOp (x.F.boost (B.pose X))

/-- Compress the position-dependent interaction to the labelled subspace. -/
def internalAction (B : Triangle) (d A : Op x.H) :=
  (∀ v, MemLp (D.atFrame v) 2 volume) ∧
  ∀ v u, let row := fun X =>
    let V := moved x B (physicalS j) X
    (B.ζ (gram X):ℂ) * ⟪D.atFrame v X, (V * d * V.adjoint) (D.atFrame u X)⟫_ℂ
    Integrable row ∧ ⟪v,A u⟫_ℂ = ∫ X, row X

def envelopeTransform (f : Space3 → ℂ) (k : Space3) :=
  ∫ r, cis (-⟪k,r⟫_ℝ) * f r

structure Envelopes where
  ξ : ℝ
  scale : 0 < ξ
  F : Fin 40 → Space3 → ℂ
  smooth : ∀ i, (∀ n : ℕ, ContDiff ℝ n (F i)) ∧ Integrable (F i) ∧
    (∫ p, ‖F i p‖^2) = 1 ∧ HasCompactSupport (envelopeTransform (F i)) ∧
    ∀ m : ℕ, Integrable (fun r => (1 + ‖r‖)^m * ‖F i r‖^2)

def packet (E : Envelopes) (j : ℕ) (X : Forty) : ℂ :=
  ∏ i, (E.ξ^(-3/2:ℝ):ℝ) * E.F i (E.ξ⁻¹ • (X i - centres i)) *
    cis (physicalS j * side i * bandSlot j i * X i 2)

def demodulated (E : Envelopes) (ρ τ : State x.H) (ε : ℝ) :=
  (∑' a, ∫⁻ X, ENNReal.ofReal
    (‖D.atFrame (x.J.symm (ρ.vec a)) X - packet E j X • τ.vec a‖^2)) ≤ ENNReal.ofReal (ε^2)

theorem momentumCycle (j : ℕ) :
    (∑ i, side i * bandSlot j i) = 0 := by
  unfold bandSlot
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  have h : (∑ i, side i * (100+(i.val:ℝ))) = 0 := by
    norm_num [side, Fin.sum_univ_succ]
  rw [h,zero_mul]

end Lab

end QG.ScalarModel
