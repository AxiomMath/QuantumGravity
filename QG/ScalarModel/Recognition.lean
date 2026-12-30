import QG.ScalarModel.KernelTests

/-! The continuum limit and its spectral criterion (Theorem 1). -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

variable {hbar : ℝ} {H K : Hilbert}

def Irreducible (D : Dynamics H hbar) : Prop :=
  ∀ A : Op H, (∀ z v, A (D.S.act (.disp z) v) = D.S.act (.disp z) (A v)) →
    ∃ c : ℂ, ∀ v, A v = c • v

def FormCore (D : Dynamics H hbar) : Prop :=
  (∀ z, D.displaced z ∈ D.energy.root.domain) ∧
    ∀ v : D.energy.root.domain, ∀ ε : ℝ, 0 < ε →
      ∃ w : D.energy.root.domain, (w : H.E) ∈ Submodule.span ℂ (Set.range D.displaced) ∧
        ‖(v : H.E) - w‖ ^ 2 + ‖D.energy.root v - D.energy.root w‖ ^ 2 < ε ^ 2

/-- Fields, waits, normal operations and translations on a *single* space.
All global instruments on reduced labels are allowed here. -/
structure Continuum (hbar : ℝ) where
  H : Hilbert
  D : Dynamics H hbar
  skew : D.S.sigma = sigma
  zeroLabel : ∀ v, D.S.act (.disp 0) v = v
  strong : ∀ v, Continuous fun z => D.S.act (.disp z) v
  irreducible : Irreducible D
  generators : ∀ z, D.S.vacuum ∈ (D.field z).operator.domain
  simple : D.simple
  core : FormCore D
  charge : Spectral H Four
  future : charge.P coneᶜ = 0
  energy : ∀ B, MeasurableSet B → D.energy.P B = charge.P (Prod.fst ⁻¹' B)
  V : Four → Unitary H H
  translates : ∀ a v, V a v = charge.bounded (character hbar a) v
  groupLaw : ∀ a b v, V a (V b v) = V (a + b) v
  stronglyContinuous : ∀ v, Continuous fun a => V a v
  time : ∀ t, V (-t, 0) = D.S.act (.wait t)
  normal : Consistent H

def Continuum.momentum (C : Continuum hbar) (i : Axis) : PartialOp C.H :=
  C.charge.mult fun p => p.2 i

def Continuum.kernel (C : Continuum hbar) : Gram Label := Matrix.gram ℂ C.D.S.column

def Continuum.column (C : Continuum hbar) : Extended → C.H.E
  | [] => C.D.S.vacuum
  | .inl z :: w => C.D.S.act (.disp z) (C.column w)
  | .inr a :: w => C.V a (C.column w)

def Continuum.extended (C : Continuum hbar) : Extension := Matrix.gram ℂ C.column

/-- A bounded pattern has finitely many independent variable dates. Repeated
dates, constants, negative waits, and adjoints of the inserted functions are allowed. -/
inductive BoundedLetter (n : ℕ) where
  | fixed (a : Letter Label)
  | date (i : Fin n)
  | energy (f : ℝ → ℂ) (hf : Continuous f) (hb : IsBoundedBorel f)
  | field (z : Label) (f : ℝ → ℂ) (hf : Continuous f) (hb : IsBoundedBorel f)
  | adj (a : BoundedLetter n)

variable {n : ℕ}

def BoundedLetter.eval (D : Dynamics H hbar) (t : Fin n → ℝ) : BoundedLetter n → Op H
  | .fixed a => (D.S.act a).toLinearIsometry.toContinuousLinearMap
  | .date i => (D.S.act (.wait (t i))).toLinearIsometry.toContinuousLinearMap
  | .energy f _ _ => D.energy.bounded f
  | .field z f _ _ => (D.field z).bounded f
  | .adj a => (a.eval D t).adjoint

def boundedWord (D : Dynamics H hbar) (w : List (BoundedLetter n)) (t : Fin n → ℝ) : Op H :=
  (w.map (BoundedLetter.eval D t)).prod

def includeOp (J : Iso H K) (B : Op H) : Op K :=
  (J.toContinuousLinearMap.comp B).comp J.toContinuousLinearMap.adjoint

abbrev Identifications (A : Arrays hbar) (C : Continuum hbar) :=
  ∀ i, Iso (A.H i) C.H

def wordError (A : Arrays hbar) (C : Continuum hbar) (J : Identifications A C)
    (w : List (BoundedLetter n)) (i : A.grid.Index) (t : Fin n → ℝ) : Op C.H :=
  includeOp (J i) (boundedWord (A.osc i).dyn w t) - boundedWord C.D w t

/-- Empty word gives the range projection, singleton letters give the two
strong comparisons. Fixed compact sets impose one common rectangular threshold. -/
def Products (A : Arrays hbar) (C : Continuum hbar) (J : Identifications A C) : Prop :=
  ∀ n (w : List (BoundedLetter n)) (T : Set (Fin n → ℝ)), IsCompact T →
    (∀ v : C.H.E, TendstoUniformlyOn
      (fun i t => wordError A C J w i t v) (fun _ => 0) A.grid.tail T) ∧
    ∀ (R : Type) [Countable R] (v : Idle C.H R) (ε : ℝ), 0 < ε →
      ∀ᶠ i in A.grid.tail, ∀ t ∈ T,
        (∑' j, ENNReal.ofReal (‖wordError A C J w i t (v j)‖ ^ 2)) < ENNReal.ofReal (ε ^ 2)

def FormLimits (A : Arrays hbar) (C : Continuum hbar) : Prop :=
  ∀ z w, ∃ (f : A.grid.Index → ℂ) (b : ℂ),
    (∀ i, let D := (A.osc i).dyn
          D.energy.form (D.displaced z) (D.displaced w) (f i)) ∧
    C.D.energy.form (C.D.displaced z) (C.D.displaced w) b ∧ Tendsto f A.grid.tail (𝓝 b)

def IncludedLimit (A : Arrays hbar) (C : Continuum hbar) (J : Identifications A C)
    {R : Type} (ρ : ∀ i, Density (Idle (A.H i) R)) (σ : Density (Idle C.H R)) : Prop :=
  ∃ τ : A.grid.Index → Density (Idle C.H R),
    (∀ i, Included (J i) (ρ i) (τ i)) ∧
    Tendsto (fun i => predual (τ i) σ) A.grid.tail (𝓝 0)

def EnergyComparison (A : Arrays hbar) (C : Continuum hbar) (J : Identifications A C) : Prop :=
  ∀ (R : Type) [Countable R] (σ : Density (Idle C.H R)),
    (∀ ρ : ∀ i, Density (Idle (A.H i) R), IncludedLimit A C J ρ σ →
      jointMean σ C.D.energy ≤ liminf (fun i => jointMean (ρ i) (A.osc i).dyn.energy) A.grid.tail) ∧
    (jointMean σ C.D.energy < ⊤ → ∃ ρ : ∀ i, Density (Idle (A.H i) R),
      IncludedLimit A C J ρ σ ∧ Tendsto (fun i => jointMean (ρ i) (A.osc i).dyn.energy)
        A.grid.tail (𝓝 (jointMean σ C.D.energy)))

structure IsLimit (A : Arrays hbar) (C : Continuum hbar) (J : Identifications A C) : Prop where
  grounds : Tendsto (fun i => J i (A.osc i).dyn.S.vacuum) A.grid.tail (𝓝 C.D.S.vacuum)
  products : Products A C J
  forms : FormLimits A C
  states : EnergyComparison A C J

def HasLimit (A : Arrays hbar) : Prop :=
  ∃ (C : Continuum hbar) (J : Identifications A C), IsLimit A C J

def Necessity (A : Arrays hbar) : Prop :=
  ∀ (C : Continuum hbar) (J : Identifications A C), IsLimit A C J →
    Tests A C.kernel C.extended

def Sufficiency (A : Arrays hbar) : Prop :=
  ∀ k l, Tests A k l → ∃ (C : Continuum hbar) (J : Identifications A C),
    C.kernel = k ∧ C.extended = l ∧ IsLimit A C J

def OntoChoice (A : Arrays hbar) : Prop :=
  ∀ k l, Tests A k l → ∃ (C : Continuum hbar) (J : Identifications A C),
    C.kernel = k ∧ C.extended = l ∧ IsLimit A C J ∧ ∀ i, Function.Surjective (J i)

def Intertwines (C D : Continuum hbar) (U : Unitary C.H D.H) : Prop :=
  U C.D.S.vacuum = D.D.S.vacuum ∧
  (∀ b v, U (C.D.S.act b v) = D.D.S.act b (U v)) ∧
  (C.extended = D.extended → ∀ a v, U (C.V a v) = D.V a (U v))

def UniqueAtKernel (hbar : ℝ) : Prop :=
  ∀ C D : Continuum hbar, C.kernel = D.kernel → ∃! U, Intertwines C D U

/-- Theorem 1. Both implications and the refinements are individually addressable. No
restriction to a chosen identification, phase fit or wall. -/
def Criterion : Prop :=
  ∀ hbar : ℝ, 0 < hbar → (∀ A : Arrays hbar, Necessity A ∧ Sufficiency A ∧ OntoChoice A) ∧
    UniqueAtKernel hbar

theorem criterionIff (h : Criterion) (hp : 0 < hbar) (A : Arrays hbar) :
    HasLimit A ↔ ∃ k l, Tests A k l := by
  obtain ⟨hn, hs, _⟩ := (h hbar hp).1 A
  constructor
  · rintro ⟨C, J, hJ⟩
    exact ⟨_, _, hn C J hJ⟩
  · rintro ⟨k, l, hkl⟩
    obtain ⟨C, J, _, _, hJ⟩ := hs k l hkl
    exact ⟨C, J, hJ⟩

theorem sufficientOfOnto (A : Arrays hbar) (h : OntoChoice A) : Sufficiency A := by
  intro k l hkl
  obtain ⟨C, J, hk, hl, hJ, _⟩ := h k l hkl
  exact ⟨C, J, hk, hl, hJ⟩

end QG.ScalarModel
