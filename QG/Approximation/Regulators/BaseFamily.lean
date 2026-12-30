import QG.Approximation.Regulators.Permanent
import QG.Approximation.Regulators.Widths

/-! Envelope bound for the actual input jet. All old tests use the permanent reference. The
completed result is an exact symbol identity on the inner box. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Geometry QG.Oscillator

variable {c : Constants} {P : WeightedAxes} {C : Chart c} {β : Series}
    {r : Permanent c} {J i : ℕ}

def siteJet (P : WeightedAxes) (C : Chart c) (β : Series) (J : ℕ) (s : Site) :=
  polyQuant c.hbar (jetList C β (P.basis s) J)

def Active (r : Permanent c) (P : WeightedAxes) (C : Chart c) (β : Series) (i J : ℕ) :=
  ∀ A : Counts, A.index ≤ i → ∃ σ, ∀ s, counts s = A → InBox (i+1) s →
    (r.ref s).StrictTrial (siteJet P C β J s) (J/2) σ

theorem siteJet_box (P : WeightedAxes) (C : Chart c) (β : Series)
    (J : ℕ) (A : Counts) {a b : ℕ} (θ : Box a b) :
    siteJet P C β J (A.box θ) = weyl c.hbar (jetSymbol P C β A.g A.s J θ) :=
  polyQuant_eq_weyl ..

theorem Active.cutoff (h : Active r P C β i J) (hJ : Even J) :
    ∃ χ : Box (i+2) (i+2) → ℝ, Continuous χ ∧ (∀ θ, χ θ ∈ Icc (0:ℝ) 1) ∧
      (∀ θ, InnerBox (i+1) θ → χ θ = 0) ∧
      ∀ θ, χ θ < 1 → ∀ A : Counts, A.index ≤ i →
        (r.here A θ).Trial (weyl c.hbar (jetSymbol P C β A.g A.s J θ)) := by
  apply simultaneous_switch
  intro A hA θ ht
  obtain ⟨σ,hσ⟩ := h A hA
  have hh := hσ (A.box θ) rfl ht
  rw [siteJet_box] at hh
  apply r.local_trial (A := A) (k := J/2) (box_jets P C β _ _ _ _ J).family _ θ hh
  intro η
  rw [Nat.two_mul_div_two_of_even hJ]
  exact jetSymbol_degree ..

abbrev EnvelopeSymbols (i : ℕ) := Box (i+2) (i+2) → PhasePoly ((i+1)+(i+1))

def baseFamily (P : WeightedAxes) (C : Chart c) (β : Series) (J : ℕ)
    (U : EnvelopeSymbols i) (A : Counts) : AtCounts (i+2) (i+2) A :=
  fun θ => jetSymbol P C β A.g A.s J θ + onCount A U θ

theorem base_polynomial (P : WeightedAxes) (C : Chart c) (β : Series)
    {U : EnvelopeSymbols i} (h : Adjustment (i+1) (i+1) J U) (A : Counts) :
    BoxPolynomial A.g A.s (baseFamily P C β J U A) :=
  (box_jets P C β _ _ _ _ J).add (h.box.resize A.g A.s)

theorem base_eq (P : WeightedAxes) (C : Chart c) (β : Series)
    (J : ℕ) (U : EnvelopeSymbols i) {A : Counts} (hA : A.index ≤ i+1) :
    onCount A (fun θ => jetSymbol P C β (i+1) (i+1) J θ + U θ) =
      baseFamily P C β J U A := by
  obtain ⟨hg,hs⟩ := Counts.bounds hA
  funext θ
  simp only [onCount,map_add,baseFamily,
    resize_jet P C β hg hs θ J (plane_bounds C _) (plane_bounds C _)]

def CanRefit (r : Permanent c) := ∀ A : Counts, ∀ a b : ℕ,
  Replaceable c.hbar A (r.Valid (a := a) (b := b) A)

theorem Active.extend (h : Active r P C β i J) (hJ : Even J) (ho : CanRefit r)
    {New : AtCounts (i+2) (i+2) (Counts.visit i) → Prop}
    (hn : Replaceable c.hbar (Counts.visit i) (fun M => r.Valid (Counts.visit i) M ∧ New M)) :
    ∃ U : EnvelopeSymbols i, Adjustment (i+1) (i+1) J U ∧ New (baseFamily P C β J U (Counts.visit i)) ∧
      (∀ A : Counts, A.index ≤ i+1 → r.Valid A (baseFamily P C β J U A)) ∧
      ∀ A : Counts, A.index ≤ i → ∀ θ, InnerBox (i+1) θ → onCount A U θ = 0 := by
  obtain ⟨χ,hχ,hb,hz,hv⟩ := h.cutoff hJ
  obtain ⟨U,hu,hn',he⟩ := rectangle_envelope (Win := fun A => r.Valid A)
    (box_jets P C β (i+1) (i+1) _ _ J) J le_rfl le_rfl (fun A _ => ho A _ _) hn hχ
  have hi := Counts.index_visit i
  rw [base_eq P C β J U hi.le] at hn'
  refine ⟨U,hu,hn'.2,?_,?_⟩
  · intro A hA
    rcases hA.eq_or_lt with ht|ht
    · rw [Counts.index_injective (ht.trans hi.symm)]
      exact hn'.1
    have ht' : A.index ≤ i := Nat.le_of_lt_succ ht
    obtain ⟨M,hm,hM⟩ := he A ht'
    intro θ
    rw [← base_eq P C β J U hA,(hM θ).1,weyl_blend]
    apply Reference.Trial.blend (hb θ) (hm θ)
    intro hy
    unfold onCount
    rw [resize_jet P C β (Counts.bounds hA).1 (Counts.bounds hA).2 θ J
      (plane_bounds C _) (plane_bounds C _)]
    exact hv θ hy A ht'
  intro A ha θ ht
  obtain ⟨_,_,hM⟩ := he A ha
  exact (hM θ).2 (hz θ ht)

end QG.Approximation
