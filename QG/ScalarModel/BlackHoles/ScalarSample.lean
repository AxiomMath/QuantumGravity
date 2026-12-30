import QG.ScalarModel.BlackHoles.Annulus

/-! Volume IV · Coherent split, unsquared signed probe and recentered conditional
characteristic function of the scalar sample. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
open scoped Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

namespace Front

abbrev Centre := ∀ n, Spins n → (Fin n → Bool) → Shell n → Mat3 → Space3
abbrev Readout := ℕ → ℂ
abbrev Fine := Tag × Bool × Readout

def retained (f : Amp) : Amp :=
  fun k i => if i = sc then f k i / Real.sqrt 2 else f k i

def sampleWave (c : Constants) (f : Amp) (y : Space3) :=
  ((c.length/(2*Real.pi))^(3/2:ℝ) : ℝ) *
    (∫ k, cis (c.length*⟪k,y⟫_ℝ)*f k sc)/Real.sqrt 2

structure Splitter (x : Realized c) where
  Y : ∀ n, x.H.E → Shell n → x.H.E
  square : ∀ v n, MemLp (Y n v) 2 volume
  isometry : ∀ v u, HasSum (fun n => ∫ y, ⟪Y n v y,Y n u y⟫_ℂ) ⟪v,u⟫_ℂ
  action : ∀ f, Annular f → ∀ n, ∀ᵐ y ∂volume, Y n (x.F.expVec f) y =
    ((∏ i, sampleWave c f (y i))/Real.sqrt n.factorial) • x.F.expVec (retained f)

structure Probes where
  n : ℕ → ℕ
  extra : ∀ j, 0 < n j
  f : ∀ j, Fin (n j) → Amp
  smooth : ∀ j i, Annular (f j i) ∧ ScalarOnly (f j i) ∧
    ∀ k b, ‖k‖ = ‖b‖ → f j i k = f j i b
  orthogonal : ∀ j i l, pairAmp (f j i) (f j l) = if i = l then 1 else 0

variable (p : Probes) (j : ℕ)
def test (c : Constants) (z : Fin (p.n j) → ℂ) (X : Space3) : Amp :=
  let g := dilate (c.length*r j) (∑ i, z i • p.f j i)
  fun k i => cis (-(c.length*⟪k,X⟫_ℝ))*g k i
def character (z : Fin (p.n j) → ℂ) (q : Readout) :=
  cis (2*(∑ i, conj (q i.val)*z i).im)

def cloud (U : Splitter x) (μ : Measure Mat3) (C : Centre)
    (z : Fin (p.n j) → ℂ) (S : Set Space3) (v : x.H.E) : ℂ :=
  let weight := Real.exp (-(∑ i, ‖z i‖^2)/2)
  ∑' k, let n := k+1
        ∫ Q, ∫ y : Shell n,
          let X := C n (fun _ => sc) (fun _ => true) y Q
          if X ∈ S then (weight:ℂ)*ev (U.Y n v y) (unitaryOp (x.F.D (test p j c z X))) else 0
          ∂volume ∂μ

def reverse (z : Fine) : Fine := (z.1,z.2.1,-z.2.2)

theorem reversal (z : Fine) : reverse (reverse z) = z := by
  simp [reverse]

end Front

end BH

end QG.ScalarModel
