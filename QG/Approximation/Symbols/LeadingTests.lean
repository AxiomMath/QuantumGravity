import QG.Approximation.Symbols.DataTests

/-! The countable intersection is on the actual sequences of real modes. A single ordered directional interpolation test suffices at each open-density step. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Geometry

abbrev Prices := ∀ n : ℕ, Contraction n → ℝ

def modeColumns (g s : ℕ) (p : Modes) : Columns g s :=
  (fun i => p.tensor i,fun i => p.scalar i)

def LeadingTests (D : Direction) (c : Constants) (w : Prices) (p : Modes) : Prop :=
  ∀ n g s a b m : ℕ, ∀ h : 5 ≤ n, ∀ z : Grid n g s, marked z →
    ∀ f : C(Box a b,ℝ), respects z f →
    datum z f ∈ affordable (w n) m
      (leadingTable D c ((show 2 ≤ 5 by decide).trans h) a b (modeColumns g s p))

def OpenDensity (D : Direction) (c : Constants) (w : Prices) (u : Modes) : Prop :=
  ∀ n g s a b m : ℕ, ∀ h : 5 ≤ n, ∀ x ∈ basic D.flow n g s a b,
    ∀ ε : ℝ, 0 < ε → Dense {p : Variations u |
      Feasible (w n) m (leadingTable D c (by omega : 2 ≤ n) a b (sectionColumns g s p)) x ε}

theorem choose_columns {D : Direction} {c : Constants} {w : Prices} {u : Modes}
    (hu : Localized u) (hd : OpenDensity D c w u) :
    ∃ (p : Modes) (P : WeightedAxes), LeadingTests D c w p ∧ P.direction = D ∧
      ∀ g s, P.modes.span g s = p.span g s := by
  have h : ∀ᶠ p in residual (Variations u), ∀ n g s a b m : ℕ, ∀ h : 5 ≤ n,
      basic D.flow n g s a b ⊆
        (affordable (w n) m (leadingTable D c ((show 2 ≤ 5 by decide).trans h) a b
          (sectionColumns g s p)) : Set (Table n g s a b)) := by
    simp only [eventually_countable_forall]
    intro n g s a b m hn
    have : SecondCountableTopology (Table n g s a b) := table_second_countable _ _ _ _ _
    exact residual_targets
      (fun ν => (leading_continuous D c (by omega : 2 ≤ n) a b ν).comp (section_continuous u g s))
      (w n) m (basic D.flow n g s a b) (hd n g s a b m hn)
  obtain ⟨b,p,P,hb,ht,hs,hD,hspan⟩ := generic_axes hu D h
  refine ⟨p,P,?_,hD,hspan⟩
  intro n g s a b' m hn z hz f hf
  have he : modeColumns g s p = sectionColumns g s b := by
    unfold modeColumns sectionColumns
    rw [ht,hs]
  rw [he]
  exact basic_complete D.flow (affordable_closed _ _ _) (hb n g s a b' m hn) hz hf

end QG.Approximation
