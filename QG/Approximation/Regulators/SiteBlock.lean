import QG.Approximation.Regulators.ChooseScale

/-! The exact output at a single site. Later arity blocks can replace the series without changing any earlier test, coefficient or action. -/

noncomputable section
open Filter Finset
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {c : Constants} {P : WeightedAxes} {C : Chart c} {β γ : Series}
    {r : Permanent c} {t : BlockTests} {J D i d : ℕ} {s : Site} {μ ε : ℝ}

def siteLayer (P : WeightedAxes) (C : Chart c) (β : Series) (d : ℕ) (s : Site) :=
  symbol (Cutoffs.restriction C β (P.basis s) d)

def SmallAt (P : WeightedAxes) (C : Chart c) (β : Series) (d : ℕ) (s : Site) :=
  ∃ v : SymbolPoly (s.g+s.s), HomogeneousList d v ∧ symbol v = siteLayer P C β d s ∧
    layerPrice c.quantum (coordinates _) d v ≤ Cutoffs.dyadic d

def OldSite (s : Site) (i : ℕ) := (counts s).index ≤ i ∧ InBox (i+1) s

structure SiteBlock (r : Permanent c) (P : WeightedAxes) (C : Chart c) (t : BlockTests)
    (γ : Series) (i J D : ℕ) (μ ε : ℝ) (s : Site) : Prop where
  block : ∃ T E, PreparedBlock (r.ref s) T E (J/2) (D/2) μ ε ∧
    siteJet P C γ D s = Reference.padded c.hbar T (J/2) (D/2) μ E ∧
    (OldSite s i → T = siteJet P C γ J s ∧
      ∀ d ∈ Ioc J D, Even d →
        siteJet P C γ d s = Reference.padded c.hbar T (J/2) (d/2) μ E)
  first : (counts s).index = i+1 → t.first s (siteJet P C γ D s)
  later : OldSite s i → ∀ d ∈ Ioc J D, Even d →
    t.later i s (siteJet P C γ J s) (siteJet P C γ d s)
  small : OldSite s i → ∀ d ∈ Ioc J D, SmallAt P C γ d s

def Reached (r : Permanent c) (P : WeightedAxes) (C : Chart c) (t : BlockTests)
    (γ : Series) (i J D : ℕ) :=
  ∃ μ : ℝ, 0 < μ ∧ (∀ A : Counts, A.index ≤ i → RadialCost c A i J D μ) ∧
    ∀ A : Counts, A.index ≤ i+1 → ∃ ε : ℝ, 0 < ε ∧
    ∀ s, counts s = A → InBox (i+2) s → SiteBlock r P C t γ i J D μ ε s

theorem Reached.active (h : Reached r P C t γ i J D) (he : Even D) (hd : J < D) :
    Active r P C γ (i+1) D := by
  obtain ⟨μ,hμ,_,h⟩ := h
  intro A ha
  obtain ⟨ε,hε,hh⟩ := h A ha
  refine ⟨μ * ((1/2) * (c.hbar/2)^(D/2)),fun s hs hb => ?_⟩
  obtain ⟨T,E,hb',ht,_⟩ := (hh s hs hb).block
  rw [ht]
  refine (hb'.intermediate (Nat.add_pos_left s.hg _) hμ hε
    (mem_Ioc.mpr ⟨?_,le_rfl⟩)).1
  have := Nat.two_mul_div_two_of_even he
  omega

theorem siteJet_agree (h : AgreesThrough D β.coeff γ.coeff) (hd : d ≤ D)
    (P : WeightedAxes) (C : Chart c) (s : Site) :
    siteJet P C β d s = siteJet P C γ d s := by
  unfold siteJet jetList
  rw [germ_prefix (h.mono hd)]

theorem SmallAt.freeze (hs : SmallAt P C γ d s)
    (h : AgreesThrough D β.coeff γ.coeff) (hd : d ≤ D) : SmallAt P C β d s := by
  unfold SmallAt siteLayer Cutoffs.restriction at *
  rwa [germ_prefix (h.mono hd)]

theorem SiteBlock.freeze (hs : SiteBlock r P C t γ i J D μ ε s)
    (h : AgreesThrough D β.coeff γ.coeff) (hd : J ≤ D) :
    SiteBlock r P C t β i J D μ ε s := by
  obtain ⟨T,E,hb,hD,hJ⟩ := hs.block
  refine ⟨⟨T,E,hb,(siteJet_agree h le_rfl P C s).trans hD,fun ho => ?_⟩,
    fun ha => ?_,fun ho d ht he => ?_,fun ho d ht =>
      (hs.small ho d ht).freeze h (mem_Ioc.mp ht).2⟩
  · rw [siteJet_agree h hd]
    exact ⟨(hJ ho).1,fun d ht he =>
      (siteJet_agree h (mem_Ioc.mp ht).2 P C s).trans ((hJ ho).2 d ht he)⟩
  · rw [siteJet_agree h le_rfl]
    exact hs.first ha
  rw [siteJet_agree h hd,siteJet_agree h (mem_Ioc.mp ht).2]
  exact hs.later ho d ht he

theorem Reached.freeze (hs : Reached r P C t γ i J D)
    (h : AgreesThrough D β.coeff γ.coeff) (hd : J ≤ D) :
    Reached r P C t β i J D := by
  obtain ⟨μ,hμ,hr,hs⟩ := hs
  refine ⟨μ,hμ,hr,fun A ha => ?_⟩
  obtain ⟨ε,hε,hh⟩ := hs A ha
  exact ⟨ε,hε,fun s ht hb => (hh s ht hb).freeze h hd⟩

end QG.Approximation
