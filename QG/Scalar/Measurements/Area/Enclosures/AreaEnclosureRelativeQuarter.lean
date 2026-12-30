import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosurePhysicalAmplifiedCore
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosurePhysicalWickEstimate
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureQuarterToLog

/-! Integrate the finite relative quarter comparison on the physical
Gaussian enclosure, with the same ordinary vacuum spectrum throughout. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Recognition QG.Spectral
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace ENNReal

namespace QG.Scalar.Laboratory.Enlargement
set_option maxHeartbeats 1400000

private theorem finiteWeylCore_bounded_of_relativeQuarter {H : Hilbert} {hbar : ℝ}
    (F : Fock H hbar) (S : StandardSubspace dialScreen)
    (KR : Spectrum areaEnclosureScreenHilbert) (J : dialScreen ≃ₛₗᵢ[starRingEnd ℂ] dialScreen)
    (hPolar : ∀ v a : dialScreen, (v,a) ∈ tomitaGraph S.toClosedSubmodule.toSubmodule ↔
      Graph (KR.mult (enclosureExpSymbol (-(1/2)))) v (J.symm a))
    (hQuarter : ∀ a ∈ S.toClosedSubmodule.symplComp, ∃ q, Graph (KR.mult (enclosureExpSymbol (1/4))) a q)
    (A D B : Spectrum H)
    (hD : coherentWeightGraph F (KR.mult (enclosureExpSymbol (1/4))) =
      (D.mult commutantQuarterSymbol).graph)
    (hB : coherentWeightGraph F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) =
      B.operator.graph)
    (hRel : ∀ (T : Op H), T ∈ Submodule.span ℂ (range fun a : S.toClosedSubmodule.symplComp =>
      screenCoherentWeyl F a) → ∀ d, Graph (D.mult commutantQuarterSymbol) (T.adjoint (T F.o)) d →
      ∃ r, Graph (A.mult commutantQuarterSymbol) (T F.o) r ∧ ‖r‖^2 ≤ ‖d‖) :
    ∀ x ∈ Submodule.span ℂ (range fun a : S.toClosedSubmodule.symplComp => screenCoherentWeyl F a F.o),
      ∀ y, Graph B.operator x y → ∃ z, Graph (A.mult commutantQuarterSymbol) x z ∧ ‖z‖ ≤ ‖y‖ := by
  intro x hx y hy
  obtain ⟨coeff,hcoeff⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  let ι := ↥coeff.support
  let c : ι → ℂ := fun i => coeff i
  let a : ι → dialScreen := fun i => i.val.val
  let T := ∑ i : ι, c i • screenCoherentWeyl F (a i)
  have hxT : T F.o = x := by
    rw [← hcoeff, Finsupp.sum, ← Finset.sum_coe_sort]
    simp only [T, sum_apply, smul_apply]
    rfl
  have hT : T ∈ Submodule.span ℂ (range fun a : S.toClosedSubmodule.symplComp =>
      screenCoherentWeyl F a) := by
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i.val))
  have ha (i : ι) : a i ∈ S.toClosedSubmodule.symplComp := i.val.property
  choose q hq using fun i => hQuarter _ (ha i)
  choose r hr using fun i => graphExists.mp (enclosureFourthWeight_domain KR (hq i))
  have hDy := coherentWeyl_adjoint_mul_quarter F KR Finset.univ c a q (fun i _ => hq i)
  rw [hD] at hDy
  have hW := (coherentFourthWeight_number_budget F KR Finset.univ c a r (fun i _ => hr i)).1
  rw [hB] at hW
  let w := ∑ i : ι, c i • screenExp F ((Real.sqrt 3 : ℂ) • r i)
  have hyw : Graph B.operator x w := by
    rw [← hxT]
    apply graphMem.mpr
    change (T F.o,w) ∈ (B.operator.graph : Set (H.E × H.E))
    simpa only [T,sum_apply,smul_apply,screenCoherentWeyl_vacuum,w] using hW
  have hWick := coherentWickFourth_of_expansion F S.toClosedSubmodule KR J hPolar c a q r ha hq hr
    (coherentWick_sector_readback F Finset.univ c a q)
  obtain ⟨z,hz,hZ⟩ := hRel T hT _ (graphMem.mpr hDy)
  refine ⟨z,hxT ▸ hz,(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [graphUnique hy hyw]
  exact hZ.trans hWick

/-- A physical enlarged algebra needs only its finite relative polar
bound to control the integrated log cost by the exact amplified
commutant spectrum. The required bound refers to the actual vacuum
modular quarter graph and the adjoint-read form on this one algebra. -/
theorem physical_enlarged_relative_log_of_quarter {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : FlatInverse e H I) (t R : ℝ) (hR : 1 ≤ R) (v : x.H.E)
    (J₀ : x.H.E ≃ₛₗᵢ[starRingEnd ℂ] x.H.E)
    (hRel :
      let S := (physical_enlargedStandard B t R hR).toClosedSubmodule
      let M := generated (screenWeylGenerators x.F S.toSubmodule)
      ∀ (A D : Spectrum x.H), A.nonnegative →
        (∀ u, u ∈ A.root.domain ↔ ∃ a, (u,a) ∈ relativePairGraph M x.F.o v) →
        (∀ u a r, (u,a) ∈ relativePairGraph M x.F.o v → Graph A.root u r → ‖r‖ ^ 2 = ‖a‖ ^ 2) →
        (∀ u w, Graph D.operator u w ↔ ∃ u', (u,u') ∈ commutantVacuumGraph x.F S ∧
          ∀ y y', (y,y') ∈ commutantVacuumGraph x.F S → ⟪u',y'⟫_ℂ = ⟪y,w⟫_ℂ) →
        ∀ (T : Op x.H), T ∈ Submodule.span ℂ (range fun a : S.symplComp => screenCoherentWeyl x.F a) →
          ∀ d, Graph (D.mult commutantQuarterSymbol) (T.adjoint (T x.F.o)) d →
          ∃ r, Graph (A.mult commutantQuarterSymbol) (T x.F.o) r ∧ ‖r‖^2 ≤ ‖d‖) :
    let S := (physical_enlargedStandard B t R hR).toClosedSubmodule
    let M := generated (screenWeylGenerators x.F S.toSubmodule)
    ∃ (A W : Spectrum x.H) (KR : Spectrum areaEnclosureScreenHilbert),
      A.nonnegative ∧ W.nonnegative ∧
      coherentWeightGraph x.F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) = W.operator.graph ∧
      (∀ (s : ℝ), 0 < s → ∀ (b : x.H.E) (X : Op x.H), X.adjoint ∈ M →
        areaColumnTrial s b v x.F.o X ≤ ∫ k, k / (s+k) ∂A.law b) ∧
      ∀ b, (∫⁻ k, ENNReal.ofReal (Real.log (1+k)) ∂A.law b) ≤
        2 * ∫⁻ k, ENNReal.ofReal (Real.log (1+k^2)) ∂W.law b := by
  intro S M
  let C := physical_enlargedStandard B t R hR
  obtain ⟨KR,J,hPolar,hHalf,hQuarter⟩ := physical_enlarged_complementary_half_quarter B t R hR
  obtain ⟨D,_,_,hD,hDG⟩ := commutantModular_exact_quarter x.F C KR J hPolar
  obtain ⟨W,hW,hWG,hCore⟩ := amplifiedWeight_spectrum_core x.F KR S J hHalf
  obtain ⟨A,hA,hDomain,hNorm,hBound⟩ := screenRelativeGraph_bound x.F C v J₀
  refine ⟨A,W,KR,hA,hW,hWG,hBound,?_⟩
  have hCoreBound := finiteWeylCore_bounded_of_relativeQuarter x.F C KR J hPolar
    (fun a ha => let ⟨q,hq,_⟩ := hQuarter a ha; ⟨q,hq⟩) A D W hDG hWG
    (hRel A D hA hDomain hNorm hD)
  exact areaDualForm_log_cost_of_quarter_core A W hA hW hCore hCoreBound

end QG.Scalar.Laboratory.Enlargement
