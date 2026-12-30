import QG.Approximation.Regulators.BandReplacement
import QG.Oscillator.MatrixRuns

/-! Prescribe separate tolerances for the inherited symbol and all mixed products. Only comparisons after the positive padding are charged to the newest rectangle. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Spectral QG.Oscillator

namespace Bands

variable {c : Constants} {A : Counts} {a b J k m h : ℕ} {L : Bands}
    {α R S ε ρ : ℝ} {P : AtCounts a b A}

def Compared (L : Bands) (c : Constants) (A : Counts) (J k m h : ℕ)
    (α R S ρ ε : ℝ) (P M : AtCounts a b A) :=
  ∃ D d F E δ, 0 < δ ∧ δ < ρ ∧
    L.Fit c A J h (guardExponent (α/4) h) S δ D d P M F E ∧
    ∀ θ, ProductComparison c.quantum (coordinates (A.g+A.s))
      (addSpectrum (E θ) (-L.κ A)) (addSpectrum (F θ) (-L.κ A))
      (bandVector (occupationBasis c.quantum (coordinates (A.g+A.s)))
        (L.input A).r (L.f A θ)) k m α R ε

theorem compare (L : Bands) (c : Constants) (J : ℕ) (hv : BoxPolynomial A.g A.s P)
    (hh : 1 ≤ h) (hm : k+m ≤ h) (ha : 0 < α) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hρ : 0 < ρ) (he : 0 < ε) :
    ∃ M, SymbolFamily M ∧ (∀ θ, RealEven (scalarSigns A.g A.s) (M θ)) ∧
      (∀ θ, PairIdeal c.hbar J (M θ - P θ)) ∧ (L.permanent c).Valid A M ∧
      L.Compared c A J k m h α R S ρ ε P M := by
  obtain ⟨D,F,hf⟩ := matrix_polynomial c.quantum (coordinates (A.g+A.s)) A.both
    (scalarSigns_sq _ _) J k m hh hm (L.family A a b) hv.family hv.parities ha hR hS
  obtain ⟨δ,d,M,E,hd,hle,hs,hf'⟩ := hf ρ ε hρ he
  have ht : L.Fit c A J h (guardExponent (α/4) h) S δ D d P M F E := fun θ => (hf' θ).1
  exact ⟨M,hs,fun θ => (ht θ).symbol.even,ht.ideal,ht.trial,
    D,d,F,E,δ,hd,hle,ht,fun θ => (hf' θ).2⟩

theorem newest (L : Bands) (c : Constants) (t : BlockTests) (i J : ℕ)
    (hh : 1 ≤ h) (hm : k+m ≤ h) (ha : 0 < α) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hρ : 0 < ρ) (he : 0 < ε)
    (ht : ∀ K P M, SymbolFamily M →
      L.Compared c (Counts.visit i) K k m h α R S ρ ε P M → t.Fresh c i J M) :
    Replaceable c.hbar (Counts.visit i) (fun M =>
      (L.permanent c).Valid (Counts.visit i) M ∧ t.Fresh c i J M) := by
  intro V hv K _
  obtain ⟨M,hs,hpar,hp,hm',hc⟩ := L.compare c K hv hh hm ha hR hS hρ he
  exact ⟨M,hs,hpar,hp,hm',ht K V M hs hc⟩

end Bands
end QG.Approximation
