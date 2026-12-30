import QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedSignedGram
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonCoefficientReflection

/-! The mixed optical Gram on raw stationary coefficients, before installing a focus. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical.PolygonView
open QG.Canonical.BH.IdleLaw (Feed Live polygonMeasure)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalStationaryReflectedGram

open PhysicalStationaryOpening (Family)
open PhysicalPolygonRead (Coefficients baseCharge rowMask)
open PhysicalPolygonRowClosure (rowMaskCLM rowMaskCLM_ae)
open PhysicalPolygonPackedMate (reflectBase mirror_volume)
open PhysicalPolygonCoefficientReflection (reflect reflect_ae)
open PhysicalPackedCoefficientSynthesis (jointContinuation coefficient coefficient_identity synthesis synthesis_memLp)
open QG.Scalar.Integration (registeredStationaryCoefficient registeredStationaryCoefficient_identity
  registeredStationaryPolygon_key_memLp)
open private late from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStationaryOpening
open private integral_zero_of_shape from QG.Scalar.BlackHoles.Microscopic.Clocks.PhysicalAdmittedSignedGram
open private reflectBase_preserving from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPackedMate

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
  {F : Barrier} {B : QG.Canonical.BH.System w f J F} {b : Radius} {p : Body.Calibration b}
  (A : Family B) (key : Live B) (G : Feed p (A.table.atKey key))

local notation "O" => A.table.atKey key
local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot
local notation "coef" => registeredStationaryCoefficient A key G

/-- Each forward coefficient is orthogonal to every reflected
coefficient under independently masked original recoil charges. -/
theorem masked_inner_reflect (z z' : Slot) {S T : Set Four}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (u v : x.H.E) :
    ⟪rowMaskCLM hS (coef z u), rowMaskCLM hT (reflect (P := O) mirror_volume (coef z' v))⟫_ℂ = 0 := by
  let μ := polygonMeasure (O).frame.μ
  let : IsProbabilityMeasure (O).frame.μ := (O).frame.uniform.1
  let hm : MeasurePreserving (O).polygonChart.mirror (volume : Measure Shape41) volume := mirror_volume
  let hR := reflectBase_preserving hm
  let hkey := registeredStationaryPolygon_key_memLp A key
  let hmeas := PhysicalSignedAdmissionMeasurable.fieldContinued_memLp
    A.charts A.copy (late A.charts A.floor key) (A.atKey key) G
  let U := jointContinuation G u z (fun e => hmeas u e z)
  let V := jointContinuation G v z' (fun e => hmeas v e z')
  have hU : coef z u = coefficient G U hkey :=
    PhysicalOrderedCoefficientMap.coefficientIdentity_unique G
      (registeredStationaryCoefficient_identity A key G z u) (coefficient_identity G U hkey)
  have hV : coef z' v = coefficient G V hkey :=
    PhysicalOrderedCoefficientMap.coefficientIdentity_unique G
      (registeredStationaryCoefficient_identity A key G z' v) (coefficient_identity G V hkey)
  have hUae : ∀ᵐ q ∂μ, coef z u q = synthesis O z U.transform q := by
    rw [hU]
    exact (synthesis_memLp O z U.square hkey).coeFn_toLp
  have hVae : ∀ᵐ q ∂μ, coef z' v q = synthesis O z' V.transform q := by
    rw [hV]
    exact (synthesis_memLp O z' V.square hkey).coeFn_toLp
  let L := rowMaskCLM hS (coef z u)
  let R := rowMaskCLM hT (reflect hm (coef z' v))
  have hAE : ∀ᵐ a ∂μ, ⟪L a,R a⟫_ℂ =
      if baseCharge a ∈ S ∧ baseCharge a ∈ T then
        ⟪synthesis O z U.transform a,
          mate x (synthesis O z' V.transform (reflectBase (O).polygonChart.mirror a))⟫_ℂ
      else 0 := by
    filter_upwards [rowMaskCLM_ae hS (coef z u), rowMaskCLM_ae hT (reflect hm (coef z' v)),
      reflect_ae hm (coef z' v), hUae, hR.quasiMeasurePreserving.ae hVae]
      with a hL hRa hRef hL' hR'
    change ⟪(rowMaskCLM hS (coef z u)) a, (rowMaskCLM hT (reflect hm (coef z' v))) a⟫_ℂ = _
    simp only [hL, hRa, rowMask, hRef, hL', hR']
    by_cases hs : baseCharge a ∈ S <;> by_cases ht : baseCharge a ∈ T <;> simp [hs, ht]
  rw [L2.inner_def]
  apply integral_zero_of_shape (P := O) (L2.integrable_inner L R)
  have hNested := Measure.ae_ae_of_ae_prod hAE
  filter_upwards [hNested] with g hg
  filter_upwards [Measure.ae_ae_of_ae_prod hg] with k hk
  filter_upwards [Measure.ae_ae_of_ae_prod hk] with ζ hζ
  have hIntegral := integral_congr_ae hζ
  change _ = ∫ y, if (ζ,k) ∈ S ∧ (ζ,k) ∈ T then _ else _ at hIntegral
  rw [hIntegral]
  by_cases h : (ζ,k) ∈ S ∧ (ζ,k) ∈ T
  · simpa only [ite_eq_left h, reflectBase] using
      PhysicalAdmittedSignedGram.synthesis_mate_shape_inner z z' U.transform V.transform g k ζ
  · simp only [ite_eq_right h, integral_zero]

end QG.Scalar.Microscopic.PhysicalStationaryReflectedGram
