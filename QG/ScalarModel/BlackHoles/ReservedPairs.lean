import QG.ScalarModel.BlackHoles.PrivateWrite

/-! Volume V · Seven TT bands in the residual variables. Vacuum, normalized two-particle
singlets and simultaneous reservation for the occupied launches. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
open scoped Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}

namespace Body
variable {H : Harmonics} (a : Reserve H)

def inSlot (j : ℕ) (h : ℝ) :=
  ∃ k ∈ neighbours j, h ∈ Set.Ioo (a.δ k/2) (a.δ k)

def vacant {n : ℕ} (c : Constants) (j : ℕ) (k : Shell n) (σ : Spins n) :=
  ∀ i, inSlot a j (frequency c (k i)) → σ i = sc

def singletPair (x : Realized c) (k i : ℕ) (v : x.H.E) :=
  ‖v‖ = 1 ∧ (∀ n, n ≠ 2 → x.F.wave n v =ᵐ[volume] 0) ∧
    ∀ᵐ p ∂volume, ∀ σ, x.F.wave 2 v p σ = (c.length^3:ℝ)*
      spinTwo a k i (c.length • p 0) (c.length • p 1) (σ 0) (σ 1)

/-- The register uses the vacuum and one two-quantum state per
positive letter. Every interval sees the same other six vacancies. -/
structure RegisterMap (x : Realized c) (a : Reserve H) where
  Q : ℕ → Op x.H
  clean : ∀ j, project (Q j) ∧ ∀ n v, ∀ᵐ p ∂volume, ∀ σ,
    x.F.wave n (Q j v) p σ = if vacant a c j p σ then x.F.wave n v p σ else 0
  insert : ℕ → ℕ → ℕ → Op x.H
  zero : ∀ j k, insert j k 0 = Q j
  joint : ∀ j, ∀ k ∈ neighbours j, ∀ m l,
    (insert j k m).adjoint * insert j k l = if m = l then Q j else 0
  action : ∀ j, ∀ k ∈ neighbours j, ∀ l,
    ∃ v, singletPair a x k l v ∧ ∀ f, Amplitude f →
      (∀ᵐ p ∂volume, inSlot a j (frequency c p) → ∀ u v, f p (tt u v) = 0) →
      insert j k (l+1) (x.F.D f x.o) = x.F.D f v

variable {w : Field x} {f : Factors x} {F : Barrier} {B : BH.System w f J F}

def missed (j : ℕ) (Q : Op x.H) (y : ℝ → x.H.E) :=
  let d := B.clock
  ∑' p : ℤ × ℕ,
    let b := p.1*weight d.s j
    let z := p.2*d.s.ζ j
    if 0 < b ∧ z ≤ 1/8 then
      ∫⁻ u in {u | 3*Δ d.s j < clockSpeed d.s j*u},
        ENNReal.ofReal (‖(1-Q) (analysed d B.Y.Z j b z y u)‖^2)
    else 0

def saved (A : Occupation B) (a : Reserve B.H) :=
  ∃ T : RegisterMap x a, ∀ q > (0:ℝ), ∀ᶠ R in atTop,
    ∀ h : R ≥ A.first, ∀ i v, ‖v‖ ≤ 1 →
      ∀ t ∈ ({startTime B R, mark false*R^3, mark true*R^3} : Set ℝ),
        ∀ j, active R j →
          let u := (A.cols i R h).atTime t v
          ∃ y, LineFibre B.clock j (blockVector B.clock j u) y ∧
            missed (B := B) j (T.Q j) y ≤ ENNReal.ofReal (R^(-q))

def twoPrices {b : Radius} (p : Calibration b) :=
  (∀ x > (0:ℝ), ∀ hard : Bool,
    Tendsto (fun W =>
      charge p hard W*(charge p hard (W+x*W^(1/4:ℝ))-charge p hard W))
      atTop (𝓝 (gap p x hard))) ∧
  ∀ a > (0:ℝ), ∀ m > (0:ℝ), ∀ e ≥ (0:ℝ),
    let U := (m/p.κ)^(8/3:ℝ)/a
    e*m < U → 0 < volumeChange p a e m ∧ charge p false (a*U) = m ∧
      charge p true (a*(U-e*m)/volumeChange p a e m) = m

theorem zeroLetter {a : Reserve H} (T : RegisterMap x a) (j k : ℕ) (v : x.H.E)
    (h : T.Q j v = v) : T.insert j k 0 v = v := by rw [T.zero, h]

end Body

end BH

end QG.ScalarModel
