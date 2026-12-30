import QG.Scalar.Fields.Flight.Instruments.FlightRotationCompact
import QG.Scalar.Fields.Operators.LabelDual
import Mathlib.Analysis.Convex.Integral

/-! Haar averaging of physical one-particle amplitudes. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Binding FlightRotationCompact
open private wickVertexDyadic_restFrame wickVertexDyadic_restFrame_mul wickVertexDyadic_restFrame_one wickVertexDyadic_lorentz_ext from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicRotationAction

set_option autoImplicit false

def flightSphericalPart (f : Amp) : RealFrameAmbient :=
  ∫ g : VacancySO3, ampLp (transformAmp (wickVertexDyadic_restFrame g) f) ∂vacancySO3Haar

private theorem flight_rotation_integrable {f : Amp} (hf : Amplitude f) :
    Integrable (fun g : VacancySO3 => ampLp (transformAmp (wickVertexDyadic_restFrame g) f))
      vacancySO3Haar :=
  (flight_rotation_continuous hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem flight_restFrame_inverse (g : VacancySO3) :
    inverseBoost (wickVertexDyadic_restFrame g) = wickVertexDyadic_restFrame g⁻¹ := by
  apply wickVertexDyadic_lorentz_ext
  apply LinearEquiv.ext
  intro p
  let A := wickVertexDyadic_restFrame g
  apply A.L.injective
  change A.L (A.L.symm p) = A.L ((wickVertexDyadic_restFrame g⁻¹).L p)
  rw [A.L.apply_symm_apply]
  have h : composeBoost A (wickVertexDyadic_restFrame g⁻¹) = identityBoost := by
    dsimp only [A]
    rw [← wickVertexDyadic_restFrame_mul, mul_inv_cancel, wickVertexDyadic_restFrame_one]
  exact (congrArg (fun C : Lorentz => C.L p) h).symm

private theorem flight_rotation_inner (g : VacancySO3) {a f : Amp}
    (ha : Amplitude a) (hf : Amplitude f) :
    ⟪ampLp (transformAmp (wickVertexDyadic_restFrame g⁻¹) a), ampLp f⟫_ℂ =
      ⟪ampLp a, ampLp (transformAmp (wickVertexDyadic_restFrame g) f)⟫_ℂ := by
  let A := wickVertexDyadic_restFrame g
  let R := wickVertexDyadic_restFrame g⁻¹
  have hR : inverseBoost A = R := flight_restFrame_inverse g
  have hAf := transform_valid A hf
  have hRa := transform_valid R ha
  have hRf := transform_valid R hAf
  have he : transformAmp R (transformAmp A f) =ᵐ[volume] f :=
    hR ▸ transform_inverse A hf
  change ⟪ampLp (transformAmp R a), ampLp f⟫_ℂ =
    ⟪ampLp a, ampLp (transformAmp A f)⟫_ℂ
  rw [← ampLp_congr hRf hf he, ampLp_inner hRa hRf, ampLp_inner ha hAf,
    transform_pair R ha hAf]

theorem flight_mean {a : Amp} (ha : Amplitude a) :
    ∃ b : Amp, Amplitude b ∧ ∀ f, Amplitude f →
      pairAmp b f = ⟪ampLp a, flightSphericalPart f⟫_ℂ := by
  let v (g : VacancySO3) := ampLp (transformAmp (wickVertexDyadic_restFrame g⁻¹) a)
  have hInt : Integrable v vacancySO3Haar :=
    ((flight_rotation_continuous ha).comp continuous_inv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hMem : ∀ᵐ g ∂vacancySO3Haar, v g ∈ screenSpace := by
    refine Eventually.of_forall fun g => ?_
    have hValid := transform_valid (wickVertexDyadic_restFrame g⁻¹) ha
    change ∀ᵐ k ∂volume, Screen k (frameRep (v g) k)
    filter_upwards [frameRep_ampLp hValid, hValid.2] with k he hs
    rwa [show frameRep (v g) k = transformAmp (wickVertexDyadic_restFrame g⁻¹) a k from he]
  let u : screenSpace := ⟨∫ g, v g ∂vacancySO3Haar,
    screenSpace.convex.integral_mem screen_closed hMem hInt⟩
  refine ⟨frameRep u, screen_valid u, fun f hf => ?_⟩
  calc
    pairAmp (frameRep u) f = ⟪∫ g, v g ∂vacancySO3Haar, ampLp f⟫_ℂ := by
      rw [← ampLp_inner (screen_valid u) hf, screen_rep]
    _ = ∫ g, ⟪v g, ampLp f⟫_ℂ ∂vacancySO3Haar := by
      rw [← inner_conj_symm, ← integral_inner hInt, ← integral_conj]
      simp_rw [inner_conj_symm]
    _ = ∫ g, ⟪ampLp a, ampLp (transformAmp (wickVertexDyadic_restFrame g) f)⟫_ℂ
        ∂vacancySO3Haar :=
      integral_congr_ae (Eventually.of_forall fun g => flight_rotation_inner g ha hf)
    _ = ⟪ampLp a, flightSphericalPart f⟫_ℂ :=
      integral_inner (flight_rotation_integrable hf) _

theorem flight_mean_bound {a f : Amp} (ha : Amplitude a) (hf : Amplitude f)
    {r ε : ℝ} (h : ∀ g : VacancySO3, |r * (pairAmp a f).im -
      r * (pairAmp a (transformAmp (wickVertexDyadic_restFrame g) f)).im| ≤ ε) :
    |r * (pairAmp a f).im - r * (⟪ampLp a, flightSphericalPart f⟫_ℂ).im| ≤ ε := by
  let v (g : VacancySO3) := ampLp (transformAmp (wickVertexDyadic_restFrame g) f)
  let L : RealFrameAmbient →L[ℝ] ℝ :=
    r • Complex.imCLM.comp ((innerSL ℂ (ampLp a)).restrictScalars ℝ)
  let c := r * (pairAmp a f).im
  have hInt : Integrable v vacancySO3Haar := flight_rotation_integrable hf
  have hAverage : (∫ g, L (v g) ∂vacancySO3Haar) = L (flightSphericalPart f) :=
    L.integral_comp_comm hInt
  have hConstant : (∫ _ : VacancySO3, c ∂vacancySO3Haar) = c := by
    rw [integral_const, probReal_univ, one_smul]
  have hPoint : ∀ᵐ g ∂vacancySO3Haar, ‖c - L (v g)‖ ≤ ε := by
    refine Eventually.of_forall fun g => ?_
    rw [Real.norm_eq_abs]
    change |c - r * (⟪ampLp a, v g⟫_ℂ).im| ≤ ε
    dsimp only [v]
    rw [ampLp_inner ha (transform_valid _ hf)]
    exact h g
  change |c - L (flightSphericalPart f)| ≤ ε
  rw [← hAverage, ← hConstant, ← integral_sub (integrable_const c) (L.integrable_comp hInt),
    ← Real.norm_eq_abs]
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hPoint

end QG.Scalar.Fields
