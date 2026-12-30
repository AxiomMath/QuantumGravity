import QG.ScalarModel.FitLaw
import QG.ScalarModel.Recognition

/-! Theorem 2. Successive graph domains, compact columns and the second order of limits. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

variable {n : ℕ} {H K : Hilbert} {hbar : ℝ} {c : Constants}

inductive Insertion where
  | energy | heat | displacement | generator

/-- Each parameter has a base label, direction and complex time. Real parameters
translate the imaginary time by t/ℏ and add the corresponding label increment. -/
abbrev Params (n : ℕ) := Fin n → Label × Label × {ζ : ℂ // 0 ≤ ζ.re}
abbrev Pattern (n : ℕ) := List (Fin n × Insertion)

def insertOp (D : Dynamics H hbar) (p : Params n) (a : Fin n → ℝ)
    (letter : Fin n × Insertion) : PartialOp H :=
  let i := letter.1
  let z := (p i).1 + a i • (p i).2.1
  match letter.2 with
  | .energy => D.energy.operator
  | .heat =>
    let ζ := (p i).2.2.val + Complex.I * (a i / hbar : ℝ)
    everywhere (D.energy.bounded fun e => Complex.exp (-ζ * (max 0 e : ℝ)))
  | .displacement => everywhere (D.S.act (.disp z)).toLinearIsometry.toContinuousLinearMap
  | .generator => (D.field z).operator

/-- Strong mixed derivatives of the true product. The predicate for order zero
asserts that the vector lies in every successive domain. -/
def ColumnAt (D : Dynamics H hbar) (w : Pattern n) (p : Params n) :
    List (Fin n) → (Fin n → ℝ) → H.E → Prop
  | [], a, v => QG.Targets.Evaluates (w.map (insertOp D p a)) D.S.vacuum v
  | i :: ds, a, v => ∃ u : ℝ → H.E, HasDerivAt u v 0 ∧
      ∀ t, ColumnAt D w p ds (a + Pi.single i t) (u t)

def ColumnClose (D : Dynamics H hbar) (E : Dynamics K hbar) (U : Unitary H K)
    (w w' : Pattern n) (d d' : List (Fin n)) (p : Params n) (a : Fin n → ℝ) (ε : ℝ) : Prop :=
  ∃ u v x y b b',
    ColumnAt D w p d a u ∧ ColumnAt D w' p d' a v ∧
    ColumnAt E w p d a x ∧ ColumnAt E w' p d' a y ∧
    ‖U u - x‖ < ε ∧ ‖U v - y‖ < ε ∧
    D.energy.form u v b ∧ E.energy.form x y b' ∧ ‖b - b'‖ < ε

def UniformColumns {ι : Type} (l : Filter ι) {F : ι → Hilbert}
    (D : ∀ i, Dynamics (F i) hbar) (E : Dynamics K hbar) (U : ∀ i, Unitary (F i) K) : Prop :=
  ∀ n (w w' : Pattern n) (d d' : List (Fin n)) (L : Set (Params n × (Fin n → ℝ))),
    IsCompact L → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ z ∈ L,
      ColumnClose (D i) E (U i) w w' d d' z.1 z.2 ε

/-- Norm of the amplified comparison on one fixed orthonormal input span.
R indexes an arbitrary separable idle. Its coefficients need not be a product. -/
def FiniteInputs (A : Arrays hbar) (C : Continuum hbar) (U : Identifications A C) : Prop :=
  ∀ m (v : Fin m → C.H.E), Orthonormal ℂ v →
  ∀ f : ∀ i, Fin m → (A.H i).E,
    (∀ j, Tendsto (fun i => U i (f i j)) A.grid.tail (𝓝 (v j))) →
    ∀ n (w : List (BoundedLetter n)) (T : Set (Fin n → ℝ)), IsCompact T →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in A.grid.tail, ∀ t ∈ T,
    ∀ (R : Type) [Countable R] (a : R → Fin m → ℂ),
      (∑' k, ∑ j, ENNReal.ofReal (‖a k j‖ ^ 2)) ≤ 1 →
      (∑' k, ENNReal.ofReal (‖∑ j, a k j •
        (U i (boundedWord (A.osc i).dyn w t (f i j)) - boundedWord C.D w t (v j))‖ ^ 2))
        < ENNReal.ofReal (ε ^ 2)

abbrev Placement (r : Regulator c) (C : Continuum c.hbar) := ∀ a, Unitary (r.H a) C.H

def CountLimits (r : Regulator c) (C : Continuum c.hbar) (U : Placement r C)
    (bg bs : ℕ) (choice : Setting bg bs r.series.threshold → Level) : Prop :=
  let A := r.array bg bs choice
  let J : Identifications A C := fun i => (U (site i)).toLinearIsometry
  (∀ᶠ i in A.grid.tail, (A.osc i).dyn.simple) ∧ IsLimit A C J ∧ FiniteInputs A C J ∧
    UniformColumns A.grid.tail (fun i => (A.osc i).dyn) C.D (fun i => U (site i))

abbrev Point (a : Site) := Variable (a.g + a.s) → ℂ

def part {g s : ℕ} (B : Resolution g s) (f : ℂ → ℝ)
    (z : Variable (g+s) → ℂ) : Label :=
  liftLabel B (WithLp.toLp 2 (fun i => f (z (.inl i))), WithLp.toLp 2 (fun i => f (z (.inr i))))

def Intrinsic (r : Regulator c) (F : ∀ a, Point a → ℂ) : Prop :=
  ∀ a b z w,
    part (r.basis a) Complex.re z = part (r.basis b) Complex.re w →
    part (r.basis a) Complex.im z = part (r.basis b) Complex.im w → F a z = F b w

def degreeTail (a : Site) (b : Series) : Filter (ℕ × Wall) :=
  (comap Prod.fst atTop) ⊓ 𝓟 {m | Even m.1 ∧ b.threshold a.g a.s ≤ m.1}

def EntireSymbol (r : Regulator c) (a : Site) (F : Point a → ℂ) : Prop :=
  AnalyticOnNhd ℂ F Set.univ ∧
  ∃ p : ℕ → SymbolPoly (a.g+a.s),
    (∀ d, Jet r.chart r.series (r.basis a) d (p d)) ∧
    (∀ R : ℝ, 0 < R → TendstoUniformlyOn (fun d => polynomialValue (p d)) F
      atTop (Metric.closedBall 0 R)) ∧
    OnCore (r.law a none).raw (r.coordinates a) c.hbar (fun f v =>
      ∃ y : ℕ → (r.H a).E,
        (∀ d, Represents (r.coordinates a) (y d) (quantize c.hbar (p d) f)) ∧
        Tendsto y atTop (𝓝 v))

def FixedDegreeLimit (r : Regulator c) (a : Site) : Prop :=
  let l := degreeTail a r.series
  let D := r.law a none
  let A := fun m => r.law a (some m)
  IsCompactOperator (resolvent D) ∧
  (∀ v, Tendsto (fun m => resolvent (A m) v) l (𝓝 (resolvent D v))) ∧
  Tendsto (fun m => (A m).bottom) l (𝓝 D.bottom) ∧
  UniformColumns (F := fun _ => r.H a) l (fun m => (A m).dyn) D.dyn
    (fun _ => LinearIsometryEquiv.refl ℂ (r.H a).E)

def DegreeFirst (r : Regulator c) (C : Continuum c.hbar) (U : Placement r C) : Prop :=
  (∃ F, Intrinsic r F ∧ ∀ a, EntireSymbol r a (F a)) ∧
  (∀ a, FixedDegreeLimit r a) ∧ ∀ bg bs, CountLimits r C U bg bs (fun _ => none)

def resolutionLoss {g s : ℕ} (B : Resolution g s) (v : Slice) : ℝ :=
  let d := v - ∑ i, B.project v i • B.frame i
  let loss := fun f : Test => ∫ k : Space3, (1 + ‖k‖) ^ 4 * ‖transform f k‖ ^ 2
  loss d.2 + ∑ i, ∑ j, loss (d.1.val i j)

/-- Additional property of the constructed lists in Volume I, as distinct from the pairing
assumption used for arbitrary arrays in recognition. -/
def ProjectionControl (r : Regulator c) : Prop :=
  ∀ bg bs (K : Set Slice), IsCompact K → ∀ ε > (0 : ℝ),
    ∀ᶠ a in (r.array bg bs actualLevel).grid.tail,
      ∀ v ∈ K, resolutionLoss (r.basis (site a)) v < ε

structure FullFit (r : Regulator c) (C : Continuum c.hbar) (U : Placement r C) : Prop where
  finite : ∀ bg bs, CountLimits r C U bg bs actualLevel
  iterated : DegreeFirst r C U
  projections : ProjectionControl r

/-- The maps in both limits depend only on the actual site. -/
theorem samePlacement {r : Regulator c} {C : Continuum c.hbar} (U : Placement r C)
    {bg bs : ℕ} (i j : Setting bg bs r.series.threshold) (e : site i = site j) :
    HEq (U (site i)) (U (site j)) := by
  rw [e]

end QG.ScalarModel
