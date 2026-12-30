import QG.ScalarModel.Motion

/-! Volume II · Noncommuting rank, quadrature and real Fourier readings. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

variable {c : Constants} {x : Realized c} {n : ℕ}

def XBasis (b : ℕ → Amp) : Prop :=
  (∀ i, Annular (b i)) ∧
  (∀ i j, (pairAmp (xWeight 2 (b i)) (xWeight 2 (b j))).re = if i = j then 1 else 0) ∧
  ∀ y, X 2 y → (∀ i, (pairAmp (xWeight 2 y) (xWeight 2 (b i))).re = 0) → y =ᵐ[volume] 0

def coordinate (c : Constants) (b : ℕ → Amp) (j : ℕ) : Amp :=
  (Complex.I / 2) • toEnergy c (xWeight 4 (b j))

def rankTest (c : Constants) (b : ℕ → Amp) (u : Fin n → ℝ) : Amp :=
  ∑ j, u j • coordinate c b j

def Mollifier (ρ : ℝ) (φ : Function4) : Prop :=
  0 < ρ ∧ (∀ k : ℕ, ContDiff ℝ k φ) ∧ (∀ p, 0 ≤ φ p) ∧
    tsupport φ ⊆ Metric.ball 0 ρ ∧ (∫ p, φ p) = 1

inductive Reading where
  | metric (i j : Index) (a : List Index) (order : a.length ≤ 2)
  | scalar (a : List Index) (order : a.length ≤ 1)
  | curvature (a b i j : Index)
  | einstein (i j : Index)
  | matter (i j : Index)

def Reading.value (g : Metric4) (φ : Function4) (p : Four) : Reading → ℝ
  | .metric i j a _ => jet4 (fun y => g y i j) a p
  | .scalar a _ => jet4 φ a p
  | .curvature a b i j => riemann g p a b i j
  | .einstein i j => ein g p i j
  | .matter i j => stress g φ p i j

structure Sampling (n : ℕ) where
  count : ℕ
  offset : Fin count → Four
  weight : Fin count → ℝ
  rank : ℕ
  grows : n ≤ rank
  positive : ∀ j, 0 < weight j

abbrev SampleSpace (a : Sampling n) := Fin a.count → Fin a.rank → ℝ
abbrev PolynomialRead (a : Sampling n) := List (ℂ × SampleSpace a)

def Quadrature (ρ : ℝ) (A : ∀ n, Sampling n) : Prop :=
  (∀ n j, ‖(A n).offset j‖ ≤ ρ) ∧ ∀ f : Function4, Continuous f →
    Tendsto (fun n => ∑ j, (A n).weight j * f ((A n).offset j)) atTop
      (𝓝 (∫ p in Metric.closedBall (0 : Four) ρ, f p))

variable (w : Field x) (e : Background x) (b : ℕ → Amp)

def finiteRead (φ : Function4) (p : Four) (a : Sampling n) (u : SampleSpace a) (r : Reading) :=
  let g := fun z => ∑ j, (a.weight j * φ (z - (p + a.offset j))) •
    liftMetric c (combination b (u j)) (e.lift (combination b (u j))) (p + a.offset j).2
  let f := fun z => ∑ j, a.weight j * φ (z - (p + a.offset j)) *
    position (combination b (u j)) sc (p + a.offset j).2
  r.value g f p

def FourierRead {a : Sampling n} (P : PolynomialRead a) (u : SampleSpace a) : ℂ :=
  (P.map fun t => t.1 * cis (∑ j, ∑ k, t.2 j k * u j k)).sum

def quantizeRead (L : ℝ) (d : History) (i : ℕ) (p : Four) {a : Sampling n}
    (P : PolynomialRead a) : Op x.H :=
  let O := (P.map fun t => t.1 • (List.ofFn fun j : Fin a.count =>
    macroscopic w L (atDate d i (p + a.offset j).1) (rankTest c b (t.2 j))).prod).sum
  (2 : ℝ)⁻¹ • (O + O.adjoint)

def Interpolates (D : Set History) (i : ℕ) (p : Four) (φ : Function4)
    {a : Sampling n} (r : Reading) (P : PolynomialRead a) : Prop :=
  ∃ K : Set (SampleSpace a), IsCompact K ∧
    (∀ d ∈ D, (fun j k => ell c (coordinate c b k.val) (segment e d i (p + a.offset j).1)) ∈
      _root_.interior K) ∧
    (∀ u ∈ K, ∀ j, inBall e.radius (combination b (u j))) ∧
    (∃ F : SampleSpace a → ℝ, HasCompactSupport F ∧ (∀ m : ℕ, ContDiff ℝ m F) ∧
      ∀ u ∈ K, F u = finiteRead e b φ p a u r) ∧
    ∀ u ∈ K, ‖FourierRead P u - finiteRead e b φ p a u r‖ ≤ ((n : ℝ) + 1)⁻¹

def Reconstruction : Prop :=
  ∀ D, GoodFamily e D → ∀ i K, Inside D i K → XBasis b →
    ∃ φ : ℝ → Function4, (∀ ρ > 0, Mollifier ρ (φ ρ)) ∧
    ∃ (A : ℝ → ∀ n, Sampling n)
      (P : ∀ ρ n, Four → Reading → PolynomialRead (A ρ n)),
      (∀ ρ > 0, Quadrature ρ (A ρ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
        (∀ p ∈ K, ∀ r, Interpolates e b D i p (φ ρ) r (P ρ n p r)) ∧
        ∀ᶠ L in atTop, ∀ d ∈ D, ∀ p ∈ K,
          let O := fun r => quantizeRead w b L d i p (P ρ n p r)
          (∀ r : Reading,
            ‖O r x.o - r.value (waitMetric e d i) (waitScalar e d i) p • x.o‖ < ε) ∧
          ∀ a j, ‖(O (.einstein a j) - (8 * Real.pi * c.G) • O (.matter a j)) x.o‖ < ε

end QG.ScalarModel
