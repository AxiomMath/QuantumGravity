import QG.Scalar.Geometry.Radial.Mesh.RadialActivationFractionCost
import QG.Scalar.Geometry.Radial.Mesh.RadialProbeProfiles

/-! The original annular factors, before compression, priced individually. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Canonical.BH.FractionSymbol
open ScalarModel.BH (units)
open private probe_pair_toEnergy probe_product_integral_le_energy
  from QG.Scalar.Geometry.Radial.Mesh.RadialActivationFractionCost
open private scalar_probe_pair_continuous from QG.Scalar.Geometry.Radial.Mesh.RadialProbeProfiles
open private amplitude_translated normAmp_translate_exact from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

/-- Each complex probe amplitude has the original Lebesgue translation
Plancherel norm and pointwise bound in scalar energy coordinates. The same
prices bound each real quadrature by contraction of the complex norm. -/
theorem signedLocal_annular_profile {p z : Amp} (hp : Annular p)
    (hz : Amplitude z) (he : Amplitude (toEnergy units (scalar z))) {C : ℝ}
    (hC : ∀ k, ‖p k sc‖ ≤ C * Real.sqrt (units.hbar * ‖k‖)) :
    let f (y : Space3) := pairAmp p (scalar (DS.translate y z))
    MemLp f 2 volume ∧
      (∀ y, ‖f y‖ ≤ normAmp (toAmp units p) * normAmp (toEnergy units (scalar z))) ∧
      (∫ y, ‖f y‖ ^ (2 : ℕ)) ≤
        (2 * Real.pi) ^ (3 : ℕ) * (C ^ 2 * normAmp (toEnergy units (scalar z)) ^ 2) := by
  intro f
  obtain ⟨hInt, hEq⟩ := scalar_probe_translation_power_integral hp hz
  have hMeas : AEStronglyMeasurable f volume :=
    (scalar_probe_pair_continuous hp.1 hz).aestronglyMeasurable
  refine ⟨(memLp_two_iff_integrable_sq_norm hMeas).2 hInt, ?_, ?_⟩
  · intro y
    change ‖pairAmp p (scalar (DS.translate y z))‖ ≤ _
    rw [probe_pair_toEnergy]
    have h := pair_bound (annular_toAmp (c := units) hp) (amplitude_translated he y)
    rwa [normAmp_translate_exact] at h
  · change (∫ y, ‖pairAmp p (scalar (DS.translate y z))‖ ^ (2 : ℕ)) ≤ _
    rw [hEq]
    exact mul_le_mul_of_nonneg_left (probe_product_integral_le_energy hp hz he hC) (by positivity)

end QG.Scalar.Fields
