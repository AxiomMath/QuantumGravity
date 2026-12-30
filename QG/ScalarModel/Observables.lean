import QG.ScalarModel.WordArray
import QG.Foundations.Targets

/-! Volume I · Spectral graphs, normal processes and comparisons with a reference. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

abbrev Space3 := EuclideanSpace ℝ (Fin 3)
abbrev Four := ℝ × Space3
abbrev PartialOp (H : Hilbert) := H.E →ₗ.[ℂ] H.E
abbrev Between (H K : Hilbert) := H.E →L[ℂ] K.E

def cone : Set Four := {p | ‖p.2‖ ≤ p.1}

def character (hbar : ℝ) (a p : Four) : ℂ :=
  Complex.exp (Complex.I * ((a.1 * p.1 - ⟪a.2, p.2⟫_ℝ) / hbar : ℝ))

def forward (hbar t e : ℝ) : ℂ := Complex.exp (-Complex.I * (t * e / hbar : ℝ))

variable {H K : Hilbert} {X : Type} [MeasurableSpace X]

def Graph (A : PartialOp H) (x y : H) : Prop := ∃ h : x ∈ A.domain, A ⟨x, h⟩ = y

def everywhere (T : Op H) : PartialOp H := T.toLinearMap.toPMap ⊤

def IsBoundedBorel (f : X → ℂ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

/-- Complex polarization, linear in the right argument. Only used with integrable
functions, in particular if both vectors belong to the multiplication domain. -/
def polarized (law : H.E → Measure X) (f : X → ℂ) (v w : H) : ℂ :=
  ((∫ x, f x ∂law (v + w)) - (∫ x, f x ∂law (v - w)) -
    Complex.I * ((∫ x, f x ∂law (v + Complex.I • w)) -
      (∫ x, f x ∂law (v - Complex.I • w)))) / 4

/-- A spectral resolution with its maximal multiplication operators. Fields
`mult` and `bounded` are only read for measurable and bounded Borel functions,
respectively. -/
structure Spectral (H : Hilbert) (X : Type) [MeasurableSpace X] where
  P : Set X → Op H
  unit : P Set.univ = 1
  symm : ∀ D, MeasurableSet D → IsSelfAdjoint (P D)
  inter : ∀ D F, MeasurableSet D → MeasurableSet F → P (D ∩ F) = P D * P F
  add : ∀ D : ℕ → Set X, (∀ n, MeasurableSet (D n)) → Pairwise (fun i j => Disjoint (D i) (D j)) →
    ∀ v, HasSum (fun n => P (D n) v) (P (⋃ n, D n) v)
  law : H.E → Measure X
  finite : ∀ v, IsFiniteMeasure (law v)
  mass : ∀ v D, MeasurableSet D → (law v).real D = ‖P D v‖ ^ 2
  mult : (X → ℂ) → PartialOp H
  domain : ∀ f, Measurable f → ∀ v, v ∈ (mult f).domain ↔
    Integrable (fun x => ‖f x‖ ^ 2) (law v)
  integral : ∀ f, Measurable f → ∀ v w : (mult f).domain,
    ⟪(v : H.E), mult f w⟫_ℂ = polarized law f v w
  real : ∀ f : X → ℝ, Measurable f → IsSelfAdjoint (mult fun x => f x)
  bounded : (X → ℂ) → Op H
  agrees : ∀ f, IsBoundedBorel f → mult f = everywhere (bounded f)

abbrev Spectrum (H : Hilbert) := Spectral H ℝ

def Spectrum.operator (A : Spectrum H) : PartialOp H := A.mult fun e => e

def Spectrum.root (A : Spectrum H) : PartialOp H := A.mult fun e => Real.sqrt e

def Spectrum.power (A : Spectrum H) (p : ℝ) : PartialOp H :=
  A.mult fun e => ((1 + e) ^ p : ℝ)

def Spectrum.nonnegative (A : Spectrum H) : Prop := A.P (Set.Iio 0) = 0

def Spectrum.form (A : Spectrum H) (v w : H) (b : ℂ) : Prop :=
  ∃ u u', Graph A.root v u ∧ Graph A.root w u' ∧ ⟪u, u'⟫_ℂ = b

def Spectrum.graphBound (A : Spectrum H) (p : ℝ) (v : H) (r : ℝ) : Prop :=
  ∃ w, Graph (A.power p) v w ∧ ‖w‖ ≤ r

def Stone (A : Spectrum H) (U : ℝ → Unitary H H) : Prop :=
  (∀ t v, U t v = A.bounded (fun e => Complex.exp (Complex.I * (t * e : ℝ))) v) ∧
  ∀ v w, HasDerivAt (fun t => U t v) (Complex.I • w) 0 ↔ Graph A.operator v w

/-- A normal state is presented by a summable family of squares. Every reading
depends only on the resulting positive nuclear operator. -/
structure Density (V : Type) [NormedAddCommGroup V] where
  vec : ℕ → V
  trace_one : HasSum (fun j => ‖vec j‖ ^ 2) 1

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def Density.read (ρ : Density V) (T : V →L[ℂ] V) : ℂ :=
  ∑' j, ⟪ρ.vec j, T (ρ.vec j)⟫_ℂ

def Density.pure (v : V) (hv : ‖v‖ = 1) : Density V where
  vec j := if j = 0 then v else 0
  trace_one := by
    simpa [apply_ite, hv] using (hasSum_ite_eq 0 (1 : ℝ))

def predual (ρ σ : Density V) (obs : Set (V →L[ℂ] V) := Set.univ) : ℝ :=
  sSup {r | ∃ T ∈ obs, ‖T‖ ≤ 1 ∧ r = ‖ρ.read T - σ.read T‖}

def Density.mean (ρ : Density H.E) (A : Spectrum H) : ℝ≥0∞ :=
  ⨆ b : {r : ℝ // 0 < r},
    ENNReal.ofReal (ρ.read (A.bounded (fun e => ↑(max 0 (min e b.val)) : ℝ → ℂ))).re

/-- Choose an orthonormal basis of any fixed separable idle. Reference matrix
elements determine the amplified state including off-diagonal coherences. -/
abbrev Idle (H : Hilbert) (R : Type) := ↥(lp (fun _ : R => H.E) 2)

def block {R : Type} (ρ : Density (Idle H R)) (i j : R) (B : Op H) : ℂ :=
  ∑' n, ⟪ρ.vec n i, B (ρ.vec n j)⟫_ℂ

def jointMean {R : Type} (ρ : Density (Idle H R)) (A : Spectrum H) : ℝ≥0∞ :=
  ⨆ b : {r : ℝ // 0 < r}, ∑' i : R,
    ENNReal.ofReal (block ρ i i (A.bounded (fun e => ↑(max 0 (min e b.val)) : ℝ → ℂ))).re

def Included {R : Type} (J : Iso H K) (ρ : Density (Idle H R))
    (σ : Density (Idle K R)) : Prop :=
  ∀ i j B, block σ i j B = block ρ i j
    ((J.toContinuousLinearMap.adjoint.comp B).comp J.toContinuousLinearMap)

def MatrixPositive {n : ℕ} (B : Fin n → Fin n → Op H) : Prop :=
  ∀ v : Fin n → H.E, 0 ≤ ∑ i, ∑ j, ⟪v i, B i j (v j)⟫_ℂ

/-- Heisenberg operation. Normality is stated by a positive predual representative
for each input, including subnormalized and zero outputs. -/
structure Operation (H K : Hilbert) where
  pull : Op K →L[ℂ] Op H
  cp : ∀ n (B : Fin n → Fin n → Op K), MatrixPositive B →
    MatrixPositive (fun i j => pull (B i j))
  normal : ∀ ρ : Density H.E, ∃ v : ℕ → K.E, Summable (fun i => ‖v i‖ ^ 2) ∧
    (∑' i, ‖v i‖ ^ 2) ≤ 1 ∧ ∀ B, ρ.read (pull B) = ∑' i, ⟪v i, B (v i)⟫_ℂ

structure Channel (H K : Hilbert) extends Operation H K where
  total : pull 1 = 1

def Applies {R : Type} (Φ : Channel H K) (ρ : Density (Idle H R))
    (σ : Density (Idle K R)) : Prop :=
  ∀ i j B, block σ i j B = block ρ i j (Φ.pull B)

/-- The promise constrains the input marginal only. -/
def HasMarginal {R : Type} (ρ : Density (Idle H R)) (τ : Density H.E) : Prop :=
  ∀ B, τ.read B = ∑' i, block ρ i i B

def completeError (Φ Ψ : Channel H K) (promise : Set (Density H.E) := Set.univ) : ℝ :=
  sSup {r | ∃ (R : Type) (_ : Countable R) (ρ : Density (Idle H R)) (τ : Density H.E),
    τ ∈ promise ∧ HasMarginal ρ τ ∧ ∃ σ σ', Applies Φ ρ σ ∧ Applies Ψ ρ σ' ∧
    r = predual σ σ'}

def Replacement (Φ : Channel H K) (σ : Density K.E) : Prop :=
  ∀ B, Φ.pull B = σ.read B • (1 : Op H)

def replacementDistance (Φ : Channel H K) (promise : Set (Density H.E) := Set.univ) : ℝ :=
  sInf {r | ∃ σ Ψ, Replacement Ψ σ ∧ r = completeError Φ Ψ promise}

/-- Settings include the accumulated record. Events refer to the new record.
The whole outcome space contains failures, timeouts and erasures. -/
structure Instrument (H K : Hilbert) (S Y : Type) [MeasurableSpace S] [MeasurableSpace Y]
    [StandardBorelSpace S] [StandardBorelSpace Y] where
  event : S → Set Y → Operation H K
  total : ∀ s, (event s Set.univ).pull 1 = 1
  countable : ∀ s (D : ℕ → Set Y), (∀ i, MeasurableSet (D i)) →
    Pairwise (fun i j => Disjoint (D i) (D j)) → ∀ (ρ : Density H.E) B,
    HasSum (fun i => ρ.read ((event s (D i)).pull B)) (ρ.read ((event s (⋃ i, D i)).pull B))
  settings : ∀ D, MeasurableSet D → ∀ (ρ : Density H.E) B,
    Measurable fun s => ρ.read ((event s D).pull B)

def Operation.probability (M : Operation H K) (ρ : Density H.E) : ℝ :=
  (ρ.read (M.pull 1)).re

def Operation.conditionalState (M : Operation H K) (ρ : Density H.E)
    (σ : Density K.E) : Prop :=
  0 < M.probability ρ ∧ ∀ B, ρ.read (M.pull B) = M.probability ρ • σ.read B

/-- Ignoring a last stage must recover the earlier unnormalized result. This
tests arbitrary settings, including a selected continuation on a fixed branch. -/
def Consistent (H : Hilbert) : Prop :=
  ∀ (K L : Hilbert) (S Y : Type) [MeasurableSpace S] [MeasurableSpace Y]
    [StandardBorelSpace S] [StandardBorelSpace Y] (I : Instrument K L S Y)
    (M : Operation H K) (s : S) (ρ : Density H.E),
    ρ.read (M.pull ((I.event s Set.univ).pull 1)) = ρ.read (M.pull 1)

theorem globalConsistency (H : Hilbert) : Consistent H := by
  intro K L S Y _ _ _ _ I M s ρ
  rw [I.total]

end QG.ScalarModel
