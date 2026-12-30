import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativeFourth
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativeQuarter
import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureTomitaForm

/-! The standard-form supplier for the logarithmic comparison on the
same enlarged algebra and actual vacuum polar data. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Recognition QG.Spectral
open scoped ClosedSubmodule ENNReal InnerProductSpace

namespace QG.Scalar.Laboratory.Enlargement

open private finiteWeylCore_bounded_of_relativeQuarter from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureRelativeQuarter

variable {K : Hilbert} {hbar : ℝ}

/-- The relative polar statement with the vacuum conjugation fixed by
the original closed commutant graph. -/
def RelativePolarOnEnclosure (F : Fock K hbar) (S : ClosedSubmodule ℝ dialScreen) (v : K.E) : Prop :=
  let M := generated (screenWeylGenerators F S.toSubmodule)
  ∀ (D A : Spectrum K) (J : K.E ≃ₛₗᵢ[starRingEnd ℂ] K.E),
    D.nonnegative → A.nonnegative →
    (∀ u : K.E, ∀ᵐ k ∂D.law u, 0 < k) →
    (∀ u w : K.E, (u,w) ∈ commutantVacuumGraph F S ↔ Graph D.root u (J.symm w)) →
    Function.Involutive J → J F.o = F.o →
    (∀ u, u ∈ A.root.domain ↔ ∃ a, (u,a) ∈ relativePairGraph M F.o v) →
    (∀ u a r, (u,a) ∈ relativePairGraph M F.o v → Graph A.root u r → ‖r‖ ^ 2 = ‖a‖ ^ 2) →
    RelativeNaturalConePolar M F.o v A J

set_option maxHeartbeats 1400000 in
/-- After the physical vacuum conjugation and the relative comparison
spectrum have been selected, the natural-cone polar identity suffices for
the full logarithmic bound. The positive comparison operator is still
the one realizing the closed adjoint-read graph of the original vector. -/
theorem physical_enlarged_relative_logForm_of_naturalCone {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : FlatInverse e H I) (t R : ℝ) (hR : 1 ≤ R) (v : x.H.E) (hv : ‖v‖ = 1)
    (hNatural : RelativePolarOnEnclosure x.F
      (physical_enlargedStandard B t R hR).toClosedSubmodule v) :
    let S := (physical_enlargedStandard B t R hR).toClosedSubmodule
    let M := generated (screenWeylGenerators x.F S.toSubmodule)
    ∃ (A W : Spectrum x.H) (KR : Spectrum areaEnclosureScreenHilbert),
      A.nonnegative ∧ W.nonnegative ∧
      TomitaSpectralForm KR (tomitaGraph (screenInterval B t ⊔ screenWhiteBand R)) ∧
      coherentWeightGraph x.F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) = W.operator.graph ∧
      (∀ (s : ℝ), 0 < s → ∀ (b : x.H.E) (X : Op x.H), X.adjoint ∈ M →
        areaColumnTrial s b v x.F.o X ≤ ∫ k, k / (s+k) ∂A.law b) ∧
      ∀ b, (∫⁻ k, ENNReal.ofReal (Real.log (1+k)) ∂A.law b) ≤
        2 * ∫⁻ k, ENNReal.ofReal (Real.log (1+k^2)) ∂W.law b := by
  intro S M
  let C := physical_enlargedStandard B t R hR
  obtain ⟨KR,J₁,hPolar,hHalf,hQuarter⟩ := physical_enlarged_complementary_half_quarter B t R hR
  obtain ⟨D,J,hD,hStrict,_,hDG,hJ,hExp,hInv,hVac⟩ :=
    commutantVacuum_polar x.F C KR J₁ hPolar
  obtain ⟨W,hW,hWG,hCore⟩ := amplifiedWeight_spectrum_core x.F KR S J₁ hHalf
  obtain ⟨A,hA,hDomain,hNorm,hBound⟩ := screenRelativeGraph_bound x.F C v J
  have hRelative := hNatural D A J hD hA hStrict hJ hInv hVac hDomain hNorm
  have hOnSpan := commutant_relativeFourth_le_of_weylSpan x.F S KR J₁ hPolar
    D A hD hA J hJ hExp hInv hVac v hv hRelative
  have hCoreBound := finiteWeylCore_bounded_of_relativeQuarter x.F C KR J₁ hPolar
    (fun a ha => let ⟨q,hq,_⟩ := hQuarter a ha; ⟨q,hq⟩) A D W hDG hWG hOnSpan
  exact ⟨A,W,KR,hA,hW,physical_enlarged_tomitaSpectralForm_of_polarGraph B t R hR KR J₁ hPolar,
    hWG,hBound,areaDualForm_log_cost_of_quarter_core A W hA hW hCore hCoreBound⟩

/-- The relative logarithmic comparison on the original enlarged algebra. -/
theorem physical_enlarged_relative_log_of_naturalCone {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band}
    (B : FlatInverse e H I) (t R : ℝ) (hR : 1 ≤ R) (v : x.H.E) (hv : ‖v‖ = 1)
    (hNatural : RelativePolarOnEnclosure x.F
      (physical_enlargedStandard B t R hR).toClosedSubmodule v) :
    let S := (physical_enlargedStandard B t R hR).toClosedSubmodule
    let M := generated (screenWeylGenerators x.F S.toSubmodule)
    ∃ (A W : Spectrum x.H) (KR : Spectrum areaEnclosureScreenHilbert),
      A.nonnegative ∧ W.nonnegative ∧
      coherentWeightGraph x.F (KR.mult ((Real.sqrt 3 : ℂ) • enclosureFourthWeight)) = W.operator.graph ∧
      (∀ (s : ℝ), 0 < s → ∀ (b : x.H.E) (X : Op x.H), X.adjoint ∈ M →
        areaColumnTrial s b v x.F.o X ≤ ∫ k, k / (s+k) ∂A.law b) ∧
      ∀ b, (∫⁻ k, ENNReal.ofReal (Real.log (1+k)) ∂A.law b) ≤
        2 * ∫⁻ k, ENNReal.ofReal (Real.log (1+k^2)) ∂W.law b := by
  obtain ⟨A,W,KR,hA,hW,_,hGraph,hTrial,hLog⟩ :=
    physical_enlarged_relative_logForm_of_naturalCone B t R hR v hv hNatural
  exact ⟨A,W,KR,hA,hW,hGraph,hTrial,hLog⟩

end QG.Scalar.Laboratory.Enlargement
