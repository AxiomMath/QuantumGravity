import QG.Approximation.Regulators.BaseFamily

/-! Finite comparison tests for the block construction. The first visit can require a comparison on the entire box after padding. The old test runs through every intervening even degree. -/

noncomputable section
open Filter Finset
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {c : Constants} {P : WeightedAxes} {C : Chart c} {β : Series}
    {r : Permanent c} {J D i : ℕ}

abbrev SiteOp (s : Site) := CoreOp (s.g+s.s)

structure BlockTests where
  first : ∀ s, SiteOp s → Prop
  later : ℕ → ∀ s, SiteOp s → SiteOp s → Prop

def vacant : BlockTests where
  first _ _ := True
  later _ _ _ _ := True

def addPairs (c : Constants) {n : ℕ} (J d : ℕ) (μ : ℝ) (T : CoreOp n)
    (e : ℕ → SymbolPoly n) :=
  Reference.padded c.hbar T (J/2) (d/2) μ (pairError c.hbar e)

/-- First fix the matrix, then the endpoint, then the scale, then interpolate.
The tolerance must work for the full divided balls. -/
def BlockTests.Fresh (t : BlockTests) (c : Constants) (i J : ℕ)
    (M : AtCounts (i+2) (i+2) (Counts.visit i)) :=
  ∀ D, Even D → J < D → (∀ θ, (M θ).totalDegree < D) →
    ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ θ e, Within c (Counts.visit i) J D e →
      t.first ((Counts.visit i).box θ) (addPairs c J D μ (weyl c.hbar (M θ)) e)

def BlockTests.Retains (t : BlockTests) (P : WeightedAxes) (C : Chart c) (β : Series)
    (i J D : ℕ) (μ : ℝ) :=
  ∀ s : Site, (counts s).index ≤ i → InBox (i+1) s →
    ∀ e, Within c (counts s) J D e → ∀ d ∈ Ioc J D, Even d →
      t.later i s (siteJet P C β J s) (addPairs c J d μ (siteJet P C β J s) e)

structure CanCompare (r : Permanent c) (P : WeightedAxes) (C : Chart c) (t : BlockTests) : Prop where
  refit : CanRefit r
  newest : ∀ i J, Even J → 4 ≤ J → Replaceable c.hbar (Counts.visit i)
    (fun M => r.Valid (Counts.visit i) M ∧ t.Fresh c i J M)
  old : ∀ β i J D, Active r P C β i J → Even J → 4 ≤ J → Even D → J < D →
    ∀ᶠ μ in 𝓝[>] (0:ℝ), t.Retains P C β i J D μ

theorem CanRefit.vacant (h : CanRefit r) (P : WeightedAxes) (C : Chart c) :
    CanCompare r P C vacant := by
  refine ⟨h,?_,?_⟩
  · intro i J _ _ V hV K hK
    obtain ⟨M,hm,he,hj,hv⟩ := h (Counts.visit i) (i+2) (i+2) V hV K hK
    exact ⟨M,hm,he,hj,hv,fun _ _ _ _ => Eventually.of_forall fun _ _ _ _ => trivial⟩
  intro β i J D _ _ _ _ _
  exact Eventually.of_forall fun _ _ _ _ _ _ _ _ _ => trivial

def Performs (t : BlockTests) (P : WeightedAxes) (C : Chart c) (β : Series)
    (i J D : ℕ) :=
  (∀ s : Site, (counts s).index = i+1 → InBox (i+2) s → t.first s (siteJet P C β D s)) ∧
  ∀ s : Site, (counts s).index ≤ i → InBox (i+1) s →
    ∀ d ∈ Ioc J D, Even d → t.later i s (siteJet P C β J s) (siteJet P C β d s)

end QG.Approximation
