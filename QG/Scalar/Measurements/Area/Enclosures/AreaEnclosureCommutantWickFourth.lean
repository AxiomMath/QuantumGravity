import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantWickInputs
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaInvolution

/-! The fourth-root bound on the ordinary carrier, conditional on the
exact sector expansion of the weighted product. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Boson.Removal QG.Recognition QG.Spectral
open QG.ScalarModel.Null QG.Canonical.Null
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

set_option maxHeartbeats 1000000

open private screenAmp screenAmp_valid screenAmp_pair from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock

variable {ι : Type} [Fintype ι] {K : Hilbert} {hbar : ℝ}

/-- The conjugated left amplitude used by the antilinear partial pairing. -/
def wickLeftAmp (q : dialScreen) : Amp := fun k σ => conj (-screenAmp q k σ)

private theorem wickLeftAmp_valid (q : dialScreen) : Amplitude (wickLeftAmp q) := by
  have h := amplitude_neg (screenAmp_valid q)
  refine ⟨fun σ => (h.1 σ).star, h.2.mono fun k hk => ?_⟩
  refine ⟨fun i j => congrArg conj (hk.1 i j), ?_, fun j => ?_⟩
  · simpa only [wickLeftAmp, Pi.neg_apply, map_sum, map_zero] using congrArg conj hk.2.1
  · simpa only [wickLeftAmp, Pi.neg_apply, map_sum, map_mul, Complex.conj_ofReal, map_zero] using
      congrArg conj (hk.2.2 j)

private theorem wickLeftAmp_pair (q r : dialScreen) :
    pairAmp (wickLeftAmp q) (wickLeftAmp r) = conj ⟪q,r⟫_ℂ := by
  rw [← screenAmp_pair]
  simp only [pairAmp, ← integral_conj, wickLeftAmp, map_sum, map_mul,
    Complex.conj_conj, map_neg, neg_mul_neg, mul_comm]

private theorem fixed_tomita_pair {S : ClosedSubmodule ℝ dialScreen} {a : dialScreen}
    (ha : a ∈ S) : (a,a) ∈ tomitaGraph S.toSubmodule :=
  ⟨a,ha,0,S.zero_mem,by simp,by simp⟩

private theorem enclosureExp_negHalf_eq :
    enclosureExpSymbol (-(1 / 2)) = fun u => (Real.exp (-u/2) : ℂ) := by
  funext u
  unfold enclosureExpSymbol
  congr 2
  ring

/-- On complementary displacement labels the contraction bounds and the
weighted-input budget hold for the exact finite ordinary Weyl columns.
The remaining hypothesis identifies the Wick series with the sectors
of the known quarter-weighted product. -/
theorem coherentWickFourth_of_expansion
    (F : Fock K hbar) (S : ClosedSubmodule ℝ dialScreen) (KR : Spectrum areaEnclosureScreenHilbert)
    (J : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen)
    (hPolar : ∀ v a : dialScreen, (v,a) ∈ tomitaGraph S.toSubmodule ↔
      Graph (KR.mult (enclosureExpSymbol (-(1 / 2)))) v (J.symm a))
    (c : ι → ℂ) (a q r : ι → dialScreen) (ha : ∀ i, a i ∈ S.symplComp)
    (hq : ∀ i, Graph (KR.mult (enclosureExpSymbol (1 / 4))) (a i) (q i))
    (hr : ∀ i, Graph (KR.mult enclosureFourthWeight) (a i) (r i)) :
    let y := ∑ i, ∑ j,
      (conj (c i) * c j * Complex.exp ⟪a i,a j⟫_ℂ) • screenExp F (-q i + q j)
    let w := ∑ i, c i • screenExp F ((Real.sqrt 3 : ℂ) • r i)
    (∀ k, sqRep (dm k) (fun p => F.wave k y p.1 p.2) =
      enclosureWickSectorColumn Finset.univ c (wickLeftAmp ∘ q) (screenAmp ∘ q)
        (screenAmp ∘ a) k) → ‖y‖ ≤ ‖w‖ ^ 2 := by
  intro y w hRead
  have hJ := tomita_logitPolar_involutive KR S.toSubmodule J
    (fun v b => by simpa only [enclosureExp_negHalf_eq] using hPolar v b)
  have hGram (i j : ι) : pairAmp (wickLeftAmp (q i)) (wickLeftAmp (q j)) =
      ⟪q i,q j⟫_ℂ := by
    rw [wickLeftAmp_pair]
    have hr' (j : ι) : (a j,a j) ∈ tomitaGraph S.symplComp.toSubmodule :=
      fixed_tomita_pair (S := S.symplComp) (ha j)
    exact (complementary_tomita_quarter_pair (H := areaEnclosureScreenHilbert)
      S KR J hPolar hJ (v := a i) (a := a i) (w := a j) (b := a j)
      (v' := q i) (a' := q i) (w' := q j) (b' := q j)
      (hr' i) (hr' j) (hq i) (hq i) (hq j) (hq j)).symm
  obtain ⟨P,T,hP,hT,hPT⟩ := enclosureFourthWeight_contractions KR
  have hA (i : ι) := (hPT (hr i) (hq i)).1
  have hQ (i : ι) := (hPT (hr i) (hq i)).2
  let b (n : ℕ) := ‖∑ i, c i • screenExpOccupation F n (r i)‖
  have hBudget : HasSum (fun n : ℕ => (3 : ℝ)^n * b n^2) (‖w‖^2) :=
    (coherentFourthWeight_number_budget F KR Finset.univ c a r (fun i _ => hr i)).2
  rw [← hBudget.tsum_eq]
  apply enclosureWickFourth_of_sector_readback F y Finset.univ c
    (fun i _ => wickLeftAmp_valid (q i)) (fun i _ => screenAmp_valid (q i))
    (fun i _ => screenAmp_valid (a i)) b (fun _ => norm_nonneg _) hBudget.summable _ _ hRead
  · exact fun u m => coherentWick_split_input F u m c a q r (wickLeftAmp ∘ q)
      (fun i => wickLeftAmp_valid (q i)) hGram P T hP hT hA hQ
  · exact fun u m => coherentWick_split_input F u m c a q r (screenAmp ∘ q)
      (fun i => screenAmp_valid (q i)) (fun i j => screenAmp_pair (q i) (q j)) P T hP hT hA hQ

/-- Both weighted columns exist on the actual enlarged physical
commutant's finite Weyl sums. The norm comparison uses one remaining
sector expansion on those very columns. -/
theorem physical_enlarged_WickFourth_of_expansion {c₀ : Constants} {x : Realized c₀}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : FlatInverse e H I) (t R : ℝ) (hR : 1 ≤ R)
    (c : ι → ℂ) (a : ι → dialScreen)
    (ha : ∀ i, a i ∈ (physical_enlargedStandard B t R hR).toClosedSubmodule.symplComp) :
    ∃ (KR : Spectrum areaEnclosureScreenHilbert) (q r : ι → dialScreen),
      let D := ∑ i, c i • screenCoherentWeyl x.F (a i)
      let y := ∑ i, ∑ j,
        (conj (c i) * c j * Complex.exp ⟪a i,a j⟫_ℂ) • screenExp x.F (-q i + q j)
      let w := ∑ i, c i • screenExp x.F ((Real.sqrt 3 : ℂ) • r i)
      (D.adjoint (D x.F.o),y) ∈ coherentWeightGraph x.F (KR.mult (enclosureExpSymbol (1 / 4))) ∧
      (D x.F.o,w) ∈ coherentWeightGraph x.F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) ∧
      ((∀ k, sqRep (dm k) (fun p => x.F.wave k y p.1 p.2) =
        enclosureWickSectorColumn Finset.univ c (wickLeftAmp ∘ q) (screenAmp ∘ q)
          (screenAmp ∘ a) k) → ‖y‖ ≤ ‖w‖ ^ 2) := by
  obtain ⟨KR,J,hOrig,_,hQuarter⟩ := physical_enlarged_complementary_half_quarter B t R hR
  choose q hq _ using fun i => hQuarter (a i) (ha i)
  choose r hr using fun i => graphExists.mp (enclosureFourthWeight_domain KR (hq i))
  refine ⟨KR,q,r,coherentWeyl_adjoint_mul_quarter x.F KR Finset.univ c a q (fun i _ => hq i),?_,?_⟩
  · have hBudget := (coherentFourthWeight_number_budget x.F KR Finset.univ c a r
      (fun i _ => hr i)).1
    simpa only [sum_apply, smul_apply,
      screenCoherentWeyl_vacuum] using hBudget
  · exact coherentWickFourth_of_expansion x.F _ KR J hOrig c a q r ha hq hr

end QG.Scalar.Laboratory.Enlargement
