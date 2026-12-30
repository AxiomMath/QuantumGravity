import QG.ScalarModel.ClassicalChart

/-! Exposition, `eq:shape`, `eq:densities`, `eq:finite-symbol` and `eq:finite-H`. One
family before all boxes. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

abbrev ShapeData := ℕ → ℝ
abbrev Wall := Set.Icc (1 : ℝ) 2

def boundedShape (θ : ShapeData) : Prop := ∃ b : ℕ, ∀ i, |θ i| ≤ b

structure Site where
  g : ℕ
  s : ℕ
  hg : 0 < g
  hs : 0 < s
  tensor : ShapeData
  scalar : ShapeData
  tensorBound : boundedShape tensor
  scalarBound : boundedShape scalar

variable {bg bs : ℕ} {J : ℕ → ℕ → ℕ}

def site (a : Setting bg bs J) : Site where
  g := a.g
  s := a.s
  hg := a.g_pos
  hs := a.s_pos
  tensor i := a.shapeG i
  scalar i := a.shapeS i
  tensorBound := ⟨bg, fun i => abs_le.mpr (a.shapeG i).property⟩
  scalarBound := ⟨bs, fun i => abs_le.mpr (a.shapeS i).property⟩

def transform (f : Function3) (k : Space3) : ℂ :=
  ((2 * Real.pi) ^ (-3/2 : ℝ) : ℝ) *
    ∫ x, Complex.exp (-Complex.I * ⟪k,x⟫_ℝ) * f x

structure ShapeFlow where
  pole : Space3
  unit : ‖pole‖ = 1
  freq : ℕ → ℝ
  independent : LinearIndependent ℚ freq
  range : ∀ j, freq j ∈ Set.Ioo (0 : ℝ) 1
  cutoff : ℝ → ℝ
  smooth : ∀ m : ℕ, ContDiff ℝ m cutoff
  edges : (∀ r, r ≤ 1 → cutoff r = 0) ∧ (∀ r, 2 ≤ r → cutoff r = 1)
  change : ShapeData → Space3 → Space3
  regular : ∀ θ, boundedShape θ → ContDiff ℝ 1 (change θ)
  radial : ∀ θ, boundedShape θ → ∀ n : Space3, ‖n‖ = 1 → ∀ r : ℝ, 0 ≤ r →
    let b := ∑' j : ℕ, (2 : ℝ) ^ (-(j : ℤ)-1) * θ (j+1) *
      Real.exp (freq j * ⟪n,pole⟫_ℝ ^ 2)
    ∃ u : ℝ → ℝ, u 0 = r ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt u (u t * cutoff (u t) * b) t) ∧
      change θ (r • n) = (Real.exp (θ 0) * u 1) • n

def Pullback (D : ShapeFlow) (θ : ShapeData) (f g : Test) : Prop :=
  ∀ k, transform g k = Real.sqrt |(fderiv ℝ (D.change θ) k).det| *
    transform f (D.change θ k)

def Shaped (D : ShapeFlow) (a : Site) (m m' : Modes) : Prop :=
  (∀ l i j, Pullback D a.tensor ((m.tensor l).val i j) ((m'.tensor l).val i j)) ∧
    ∀ l, Pullback D a.scalar (m.scalar l) (m'.scalar l)

abbrev Phase (n : ℕ) := Coord n × Coord n
abbrev Variable (n : ℕ) := Fin n ⊕ Fin n
abbrev SymbolPoly (n : ℕ) := List (ℝ × List (Variable n))

variable {g s n : ℕ} {c : Constants} {H : Hilbert}

def liftLabel (B : Resolution g s) (x : Phase (g + s)) : Label :=
  (∑ i, x.1 i • B.frame i, ∑ i, x.2 i • B.frame i)

def polynomialValue (p : SymbolPoly n) (z : Variable n → ℂ) : ℂ :=
  (p.map fun m => (m.1 : ℂ) * (m.2.map z).prod).sum

def realPoint (x : Phase n) : Variable n → ℂ := Sum.elim (fun i => x.1 i) (fun i => x.2 i)

def AnalyticData (C : Chart c) (b : Series) (B : Resolution g s) : Prop :=
  AnalyticAt ℝ (fun x => C.energy (liftLabel B x)) 0 ∧
  (∀ᶠ x in 𝓝 (0 : Phase (g+s)), smallData C.radius (liftLabel B x)) ∧
  ∀ j, ∀ a ∈ b.coeff j,
    (∀ᶠ x in 𝓝 (0 : Phase (g+s)), Integrable (a.2.density C (liftLabel B x))) ∧
    AnalyticAt ℝ (fun x => ∫ y, a.2.density C (liftLabel B x) y) 0

/-- Taylor jet of the *whole* restriction, including the higher terms of
lower arities, prior to adding the wall of degree d+2. -/
def Jet (C : Chart c) (b : Series) (B : Resolution g s) (d : ℕ)
    (p : SymbolPoly (g+s)) : Prop :=
  ∀ x, polynomialValue p (realPoint x) =
    ((∑ j ∈ Finset.range (d+1), iteratedDeriv j
      (fun t : ℝ => b.germ C d (liftLabel B (t • x))) 0 / (j.factorial : ℝ)) : ℝ)

def WallAdded (b : Series) (d : ℕ) (strength : Wall) (p q : SymbolPoly n) : Prop :=
  ∀ x, polynomialValue q (realPoint x) = polynomialValue p (realPoint x) +
    (strength.val * b.wall d * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) ^ (d/2 + 1) : ℝ)

abbrev Wave (n : ℕ) := Coord n → ℂ

def canonical (hbar : ℝ) (v : Variable n) (f : Wave n) : Wave n :=
  match v with
  | .inl i => fun x => x i * f x
  | .inr i => fun x => -Complex.I * hbar * fderiv ℝ f x (EuclideanSpace.single i 1)

def orderedMonomial (hbar : ℝ) (l : List (Variable n)) (f : Wave n) : Wave n :=
  fun x => (∑ σ : Equiv.Perm (Fin l.length),
    (List.ofFn (fun i => l[σ i])).foldr (canonical hbar) f x) / (l.length.factorial : ℂ)

def quantize (hbar : ℝ) (p : SymbolPoly n) (f : Wave n) : Wave n :=
  fun x => (p.map fun m => (m.1 : ℂ) * orderedMonomial hbar m.2 f x).sum

def Hermite (hbar : ℝ) (f : Wave n) : Prop :=
  ∃ p : MvPolynomial (Fin n) ℂ, ∀ x, f x =
    MvPolynomial.eval (fun i => (x i : ℂ)) p * Real.exp (-‖x‖ ^ 2 / (2 * hbar))

def Represents (U : H.E ≃ₗᵢ[ℂ] Osc n) (v : H.E) (f : Wave n) : Prop :=
  ∀ᵐ x ∂volume, U v x = f x

def OnCore (A : PartialOp H) (U : H.E ≃ₗᵢ[ℂ] Osc n) (hbar : ℝ)
    (P : Wave n → H.E → Prop) : Prop :=
  (∀ f, Hermite hbar f → ∃ v w, Represents U v f ∧ P f w ∧ Graph A v w) ∧
  ∀ v w, Graph A v w ↔ (v,w) ∈ closure {a : H.E × H.E |
    ∃ f, Hermite hbar f ∧ Represents U a.1 f ∧ P f a.2}

def resolvent {hbar : ℝ} (A : Oscillator H hbar g s) : Op H :=
  A.dyn.energy.bounded fun e => ((e + A.bottom : ℝ) - Complex.I)⁻¹

def NumberGraph {hbar : ℝ} (A : Oscillator H hbar g s) (d : ℕ) : Prop :=
  ∃ N : Spectrum H, N.nonnegative ∧
    (∀ f : Wave (g+s), Hermite hbar f → ∀ v, Represents A.coord v f →
      ∃ w, Graph N.operator v w ∧ Represents A.coord w fun x =>
        ((∑ i : Fin (g+s), (canonical hbar (.inl i) (canonical hbar (.inl i) f) x +
          canonical hbar (.inr i) (canonical hbar (.inr i) f) x)) -
          (hbar * (g+s : ℕ) : ℝ) * f x) / (2 * hbar)) ∧
    A.raw.domain = (N.power ((d/2+1 : ℕ) : ℝ)).domain

def FiniteLaw (C : Chart c) (b : Series) (d : ℕ) (strength : Wall)
    (A : Oscillator H c.hbar g s) : Prop :=
  ∃ p q, Jet C b A.B d p ∧ WallAdded b d strength p q ∧
    OnCore A.raw A.coord c.hbar (fun f w => Represents A.coord w (quantize c.hbar q f)) ∧
    IsCompactOperator (resolvent A) ∧ NumberGraph A d

/-- Common carriers even across boxes. `none` means infinite total degree
at this fixed span. -/
abbrev Level := Option (ℕ × Wall)

structure Regulator (c : Constants) where
  chart : Chart c
  flow : ShapeFlow
  original : Modes
  series : Series
  H : Site → Hilbert
  basis : ∀ a : Site, Resolution a.g a.s
  coordinates : ∀ a : Site, (H a).E ≃ₗᵢ[ℂ] Osc (a.g + a.s)
  law : ∀ a : Site, Level → Oscillator (H a) c.hbar a.g a.s
  shapes : ∀ a, Shaped flow a original (basis a).modes
  analytic : ∀ a, AnalyticData chart series (basis a)
  axes : ∀ a l, (law a l).B = basis a
  sameSpace : ∀ a l, (law a l).coord = coordinates a
  prescribed : ∀ a d, Even d → series.threshold a.g a.s ≤ d →
    ∀ strength, FiniteLaw chart series d strength (law a (some (d, strength)))
  pairing : ∀ bg bs z w,
    Tendsto (fun i : Setting bg bs series.threshold => (basis (site i)).skew z w)
      (Setting.removal bg bs series.threshold) (𝓝 (sigma z w))

def Regulator.array (r : Regulator c) (bg bs : ℕ)
    (choice : Setting bg bs r.series.threshold → Level) : Arrays c.hbar where
  grid := boxGrid bg bs r.series.threshold
  H i := r.H (site i)
  osc i := r.law (site i) (choice i)
  pairing z w := by
    have he : (fun i : Setting bg bs r.series.threshold =>
        (r.law (site i) (choice i)).dyn.S.sigma z w) =
        (fun i => (r.basis (site i)).skew z w) := by
      funext i
      rw [Oscillator.skew, r.axes]
    exact he.symm ▸ r.pairing bg bs z w

def actualLevel (i : Setting bg bs J) : Level := some (i.degree, i.wall)

end QG.ScalarModel
