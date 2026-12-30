import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureModularQuarter
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureWickSeries

/-! The fourth-root bound for the actual enlarged commutant modular operator. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Spectral QG.Recognition
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

/-- The finite Weyl estimate on the physical modular quarter power, with
its exact fourth-power input budget computed on the same Fock columns. -/
theorem physical_enlarged_commutant_WickFourth {ι : Type} [Fintype ι]
    {c₀ : Constants} {x : Realized c₀} {e : QG.Canonical.Background x}
    {H : Harmonics} {I : Band} (B : FlatInverse e H I) (t R : ℝ) (hR : 1 ≤ R)
    (c : ι → ℂ) (a : ι → dialScreen)
    (ha : ∀ i, a i ∈ (physical_enlargedStandard B t R hR).toClosedSubmodule.symplComp) :
    let S := (physical_enlargedStandard B t R hR).toClosedSubmodule
    let T := ∑ i, c i • screenCoherentWeyl x.F (a i)
    ∃ (D : Spectrum x.H) (KR : Spectrum areaEnclosureScreenHilbert) (q r : ι → dialScreen),
      let y := ∑ i, ∑ j, (conj (c i) * c j * Complex.exp ⟪a i,a j⟫_ℂ) • screenExp x.F (-q i + q j)
      let w := ∑ i, c i • screenExp x.F ((Real.sqrt 3 : ℂ) • r i)
      D.nonnegative ∧
      (∀ v w : x.H.E, Graph D.operator v w ↔
        ∃ v', (v,v') ∈ commutantVacuumGraph x.F S ∧
          ∀ z z' : x.H.E, (z,z') ∈ commutantVacuumGraph x.F S →
            ⟪v',z'⟫_ℂ = ⟪z,w⟫_ℂ) ∧
      Graph (D.mult commutantQuarterSymbol) (T.adjoint (T x.F.o)) y ∧
      (T x.F.o,w) ∈ coherentWeightGraph x.F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) ∧
      ‖y‖ ≤ ‖w‖ ^ 2 := by
  intro S T
  obtain ⟨KR,J,hOrig,_,hQuarter⟩ := physical_enlarged_complementary_half_quarter B t R hR
  obtain ⟨D,hPos,_,hD,hG⟩ := commutantModular_quarter x.F
    (physical_enlargedStandard B t R hR) KR J hOrig
  choose q hq _ using fun i => hQuarter (a i) (ha i)
  choose r hr using fun i => graphExists.mp (enclosureFourthWeight_domain KR (hq i))
  refine ⟨D,KR,q,r,hPos,hD,graphMem.mpr
    (hG (coherentWeyl_adjoint_mul_quarter x.F KR Finset.univ c a q (fun i _ => hq i))),?_,?_⟩
  · have hBudget := (coherentFourthWeight_number_budget x.F KR Finset.univ c a r
      (fun i _ => hr i)).1
    simpa only [T, sum_apply, smul_apply, screenCoherentWeyl_vacuum] using hBudget
  · exact coherentWickFourth_of_expansion x.F S KR J hOrig c a q r ha hq hr
      (coherentWick_sector_readback x.F Finset.univ c a q)

end QG.Scalar.Laboratory.Enlargement
