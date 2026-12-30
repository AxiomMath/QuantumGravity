import QG.ScalarModel.Fock

/-! Volume I · Fourier multiplier of the cubic and finite-rank Wick differences. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

structure ShearCut where
  first : ℕ
  rho : ℝ → ℝ
  mu : ℝ → ℝ
  smooth : ∀ n : ℕ, ContDiff ℝ n rho ∧ ContDiff ℝ n mu
  support : tsupport rho ⊆ Set.Ioo (1/2 : ℝ) 2
  positive : ∀ t, 0 ≤ rho t
  partition : ∀ t : ℝ, 0 < t → HasSum (fun j : ℤ => rho (2 ^ j * t)) 1
  step : Monotone mu ∧ (∀ t, t ≤ 1 → mu t = 0) ∧ (∀ t, 2 ≤ t → mu t = 1)

def ShearCut.weight (cut : ShearCut) (k : Fin 3 → Space3) : ℝ :=
  ∑' j : ℕ, let r := (2 : ℝ) ^ (j + cut.first)
            cut.rho (r * Real.sqrt (∑ i, ‖k i‖ ^ 2)) *
              ∏ i, cut.mu (r * Real.sqrt (Real.log (2+r)) * ‖k i‖)

/-- Extract the complex multilinear symbol from the density, retaining
divergences. Spatial derivatives act on the three plane waves. -/
abbrev CMetric := Space3 → Matrix Axis Axis ℂ

def cd (f : Space3 → ℂ) (j : Axis) (x : Space3) : ℂ := fderiv ℝ f x (axis j)

def cg (h : CMetric) (x : Space3) (a i j : Axis) : ℂ :=
  (∑ b, (h x)⁻¹ a b *
    (cd (fun y => h y b j) i x + cd (fun y => h y b i) j x -
      cd (fun y => h y i j) b x)) / 2

def curvatureDensity (h : CMetric) (x : Space3) : ℂ :=
  (h x).det ^ (1/2 : ℂ) * ∑ i, ∑ j, (h x)⁻¹ i j *
    ∑ k, (cd (fun y => cg h y k i j) k x - cd (fun y => cg h y k i k) j x +
      ∑ l, (cg h x k k l * cg h x l i j - cg h x k j l * cg h x l i k))

def tensorCubic (q p : CMetric) : ℂ :=
  (q 0 * p 0 * p 0).trace -
    2 * iteratedDeriv 3 (fun t : ℝ => curvatureDensity (fun x => 1 + (t : ℂ) • q x) 0) 0 / 6

def waveTensor (v : Amp) (k : Space3) : CMetric :=
  fun x => Matrix.of fun i j => Complex.exp (Complex.I * ⟪k,x⟫_ℝ) * v k (tt i j)

def cubicKernel (c : Constants) (v : Amp) (k : Fin 3 → Space3) : ℂ :=
  let A := fun j => waveTensor v (k j)
  let Q := fun j => (-Complex.I / ‖k j‖) • A j
  let T := (∑ s ∈ (Finset.univ : Finset (Fin 3)).powerset,
    (-1 : ℂ) ^ (3 - s.card) * tensorCubic (∑ j ∈ s, Q j) (∑ j ∈ s, A j)) / 6
  let B := (∑ i, ∑ j, v (k 0) (tt i j) * (k 1 i * k 2 j : ℝ)) *
    v (k 1) sc * v (k 2) sc / (2 * (∏ j, ‖k j‖ : ℝ))
  c.kappa * ((2 * Real.pi) ^ (-3/2 : ℝ) : ℝ) * (Complex.I * T + B) /
    (∑ j, ‖k j‖ : ℝ)

def cutDensity (c : Constants) (cut : ShearCut) (v : Amp) (p : Space3 × Space3) : ℂ :=
  let k := ![p.1, p.2, -p.1 - p.2]
  cut.weight k * cubicKernel c v k

def primitive (c : Constants) (cut : ShearCut) (v : Amp) : ℝ :=
  (∫ p, cutDensity c cut v p).re

def commutingShift (z : Label) (k : Space3) (i : Component) : ℂ :=
  if i = sc then ‖k‖ * fourierSlice z.1 k i else fourierSlice z.2 k i

def undoScalar (f : Amp) (k : Space3) (i : Component) : ℂ :=
  if i = sc then -Complex.I * f k i else f k i

def white (hbar : ℝ) (f : Amp) (k : Space3) (i : Component) : ℂ :=
  Real.sqrt (hbar * ‖k‖ / 2) * f k i

def RealSection (f : Amp) : Prop := Amplitude f ∧ realMate f =ᵐ[volume] f

def RealFrame (e : ℕ → Amp) : Prop :=
  (∀ i, RealSection (e i)) ∧ (∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) ∧
    ∀ f, RealSection f → (∀ i, pairAmp (e i) f = 0) → f =ᵐ[volume] 0

def combination (e : ℕ → Amp) {n : ℕ} (a : Fin n → ℝ) : Amp :=
  ∑ j, a j • e j.val

variable {H : Hilbert} {c : Constants}

def wickDifference (c : Constants) (cut : ShearCut) (e : ℕ → Amp) (z : Label)
    {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  let p := white c.hbar (combination e a)
  let d := commutingShift z
  let A := primitive c cut
  A (p + d) - A p - ∑ i : Fin n,
    let w := white c.hbar (e i.val)
    (A (d + w) + A (d - w) - 2 * A d) / 2

/-- The spectral characteristic fixes the Gaussian realization in the
commuting coordinates. The operator limit is taken on each vector. -/
structure CutField (c : Constants) (H : Hilbert) (F : Fock H c.hbar) where
  cut : ShearCut
  basis : ℕ → Amp
  frame : RealFrame basis
  joint : ∀ n, Spectral H (Fin n → ℝ)
  commuting : ∀ n (a : Fin n → ℝ) v,
    (joint n).bounded (fun x => Complex.exp (-Complex.I * (∑ i, a i * x i : ℝ))) v =
      F.D (undoScalar (combination basis a)) v
  integral : ∀ n (a : Fin n → ℝ) z, Integrable
    (cutDensity c cut (white c.hbar (combination basis a) + commutingShift z))
  measurable : ∀ z n, Measurable (wickDifference c cut basis z (n := n))
  W : Label → Unitary H H
  action : ∀ z v, Tendsto (fun n : ℕ => F.D (amplitude c.hbar z)
    ((joint n).bounded (fun x => forward c.hbar 1 (wickDifference c cut basis z x)) v))
    atTop (𝓝 (W z v))

def Inequivalent {F : Fock H c.hbar} (W : CutField c H F) : Prop :=
  ¬ ∃ U : Unitary H H, ∀ z v, U (W.W z v) = F.D (amplitude c.hbar z) (U v)

end QG.ScalarModel
