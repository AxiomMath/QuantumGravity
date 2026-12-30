import QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyColumns
import QG.Scalar.Fields.Slices.SliceProbeEnergy

/-! The original Fourier representative of the native energy chart in physical units. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields
open ScalarModel Boson
open ScalarModel.BH (units)
open private band_valid energyAmp energy_valid from QG.Scalar.Fields.Energy.Traces.SignedCorrectionFreeEnergyColumns

set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4096

/-- Divide the installed energy representative by the physical square-root
frequency weight. The zero-frequency value is on a volume-null set. -/
def signedFreeNativeEnergyRep {b : ℝ} (z : SignedFreeNativeEnergy b) : Amp :=
  toAmp units (frameRep (z : RealFrameAmbient))

private theorem energyAmp_eq {f : Amp} : energyAmp f = toEnergy units f := by
  funext k i
  simp [energyAmp, weightAmp, toEnergy, weightedAmp, units, Complex.real_smul, smul_eq_mul]

private theorem amplitude_of_ae_eq {f g : Amp} (hf : Amplitude f) (h : f =ᵐ[volume] g) :
    Amplitude g := by
  refine ⟨fun i => (hf.1 i).ae_eq (h.fun_comp fun z => z i), ?_⟩
  filter_upwards [hf.2, h] with k hk he using he ▸ hk

/-- On an original native input, the chart recovers the same Fourier amplitude. -/
theorem signedFreeNativeEnergyRep_read {b : ℝ} (x : SignedFreeNativeBand b) :
    signedFreeNativeEnergyRep ((signedFreeNativeEnergyRead b).rangeRestrict x) =ᵐ[volume]
      frameRep x := by
  have h : frameRep (signedFreeNativeEnergyRead b x) =ᵐ[volume] toEnergy units (frameRep x) := by
    simpa only [signedFreeNativeEnergyRead, LinearMap.coe_mk, AddHom.coe_mk, ← energyAmp_eq] using
      frameRep_ampLp (energy_valid x)
  refine EventuallyEq.trans ?_ (toAmp_toEnergy units (frameRep x))
  filter_upwards [h] with k hk
  change (Real.sqrt (units.hbar * ‖k‖))⁻¹ • frameRep (signedFreeNativeEnergyRead b x) k =
    (Real.sqrt (units.hbar * ‖k‖))⁻¹ • toEnergy units (frameRep x) k
  rw [hk]

theorem signedFreeNativeEnergyRep_valid {b : ℝ} (z : SignedFreeNativeEnergy b) :
    Amplitude (signedFreeNativeEnergyRep z) := by
  obtain ⟨x, rfl⟩ := (signedFreeNativeEnergyRead b).surjective_rangeRestrict z
  exact amplitude_of_ae_eq (band_valid x) (signedFreeNativeEnergyRep_read x).symm

/-- The physical energy of the representative is the given chart coordinate. -/
theorem signedFreeNativeEnergyRep_energy {b : ℝ} (z : SignedFreeNativeEnergy b) :
    toEnergy units (signedFreeNativeEnergyRep z) =ᵐ[volume] frameRep (z : RealFrameAmbient) := by
  filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
  have hp : 0 < Real.sqrt (units.hbar * ‖k‖) :=
    Real.sqrt_pos.mpr (mul_pos units.quantum (norm_pos_iff.mpr hk))
  exact smul_inv_smul₀ hp.ne' (frameRep (z : RealFrameAmbient) k)

private theorem energy_coord_valid {b : ℝ} (z : SignedFreeNativeEnergy b) :
    Amplitude (frameRep (z : RealFrameAmbient)) := by
  obtain ⟨x, rfl⟩ := (signedFreeNativeEnergyRead b).surjective_rangeRestrict z
  exact amplitude_of_ae_eq (energy_valid x) (frameRep_ampLp (energy_valid x)).symm

theorem signedFreeNativeEnergyRep_energy_valid {b : ℝ} (z : SignedFreeNativeEnergy b) :
    Amplitude (toEnergy units (signedFreeNativeEnergyRep z)) :=
  amplitude_of_ae_eq (energy_coord_valid z) (signedFreeNativeEnergyRep_energy z).symm

theorem signedFreeNativeEnergyRep_norm {b : ℝ} (z : SignedFreeNativeEnergy b) :
    normAmp (toEnergy units (signedFreeNativeEnergyRep z)) = ‖z‖ := by
  have h : ampLp (toEnergy units (signedFreeNativeEnergyRep z)) = (z : RealFrameAmbient) :=
    (ampLp_congr (signedFreeNativeEnergyRep_energy_valid z) (energy_coord_valid z)
      (signedFreeNativeEnergyRep_energy z)).trans (frameRep_ext (frameRep_ampLp (energy_coord_valid z)))
  rw [← ampLp_norm (signedFreeNativeEnergyRep_energy_valid z), h]
  rfl

theorem signedFreeNativeEnergyRep_add {b : ℝ} (u v : SignedFreeNativeEnergy b) :
    signedFreeNativeEnergyRep (u + v) =ᵐ[volume]
      signedFreeNativeEnergyRep u + signedFreeNativeEnergyRep v := by
  filter_upwards [frameRep_add (u : RealFrameAmbient) (v : RealFrameAmbient)] with k hk
  simp only [signedFreeNativeEnergyRep, toAmp, weightedAmp, Submodule.coe_add, hk,
    Pi.add_apply, smul_add]

theorem signedFreeNativeEnergyRep_smul {b : ℝ} (r : ℝ) (u : SignedFreeNativeEnergy b) :
    signedFreeNativeEnergyRep (r • u) =ᵐ[volume] (r : ℂ) • signedFreeNativeEnergyRep u := by
  filter_upwards [frameRep_smul (r : ℂ) (u : RealFrameAmbient)] with k hk
  change frameRep ((r : ℂ) • (u : RealFrameAmbient)) k = _ at hk
  simp only [signedFreeNativeEnergyRep, toAmp, weightedAmp, Pi.smul_apply]
  change (Real.sqrt (units.hbar * ‖k‖))⁻¹ • frameRep ((r : ℂ) • (u : RealFrameAmbient)) k =
    (r : ℂ) • (Real.sqrt (units.hbar * ‖k‖))⁻¹ • frameRep (u : RealFrameAmbient) k
  rw [hk, Pi.smul_apply, smul_comm]

end QG.Scalar.Fields
