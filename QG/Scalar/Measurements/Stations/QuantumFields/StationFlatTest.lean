import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCore
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatFlux
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatTestBound

/-! Flat annular tests on the affine interval, including the energy-domain error estimate. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Classical ContDiff Topology

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Area.Cone
open Barriers (modes)
open private flatCore_data from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatCore
open private stationFlat_mode_pairing from QG.Scalar.Measurements.Stations.QuantumFields.StationFlatTestBound

set_option autoImplicit false
set_option maxHeartbeats 1050000

variable {c : Constants} {I : Band} {B : ℝ} {z f : Amp} {U : ℝ → Rays} {F G : Profile}

/-- Smooth finite data require only the derivative of the annular ray test
on the marked segment, even though its Fourier pairing uses the whole ray. -/
theorem stationFlat_core_flux (hz : Annular z) (hU : Canonical.FlatCone.RaysAt c I z U)
    (s : Finset ModeIndex) (hG : smoothList G (Ioo 0 B)) :
    (∑ j ∈ s, ∫ r in Ioc 0 B, deriv (Canonical.FlatCone.profile c modes z U j) r * G j r) =
      Real.sqrt c.hbar * (pairAmp z (stationFlatSum c I s G)).im := by
  have he (j : ModeIndex) :
      (∫ r in Ioc 0 B, deriv (Canonical.FlatCone.profile c modes z U j) r * G j r) =
        c.hbar * (pairAmp z (modeAmp c I j (G j))).im := by
    obtain ⟨hg,hc,hs⟩ := flatCore_data hG j
    rw [← (stationFlat_profile_flux c I hz hU j hg hc (hs.trans Ioo_subset_Ioi_self)).2]
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro r hr
    have h0 : r ∉ tsupport (G j) := fun h => hr.2 (Ioo_subset_Ioc_self (hs h))
    rw [image_eq_zero_of_notMem_tsupport h0,mul_zero]
  simp only [he,← Finset.mul_sum,stationFlatSum_pair c I s G hz.1,Complex.im_ofReal_mul,
    Complex.im_sum,← mul_assoc,Real.mul_self_sqrt c.quantum.le]

/-- A convergent physical pairing differs from its finite smooth approximation
by at most the half-norm distance times the norm of the same annular probe. -/
theorem stationFlat_pair_error (hb : 0 < B)
    (hz : Annular z) (hU : Canonical.FlatCone.RaysAt c I z U)
    (hF : energyDomain false B F)
    (hd : ∀ j, IntegrableOn (deriv (Canonical.FlatCone.profile c modes z U j)) (Ioc 0 B))
    (hPair : HasSum (fun j => ∫ r in Ioc 0 B, deriv (Canonical.FlatCone.profile c modes z U j) r *
        F j r) (Real.sqrt c.hbar * (pairAmp z f).im))
    (s : Finset ModeIndex) (hG : smoothList G (Ioo 0 B)) (hs : Function.support G ⊆ ↑s) :
    |(pairAmp z f).im - (pairAmp z (stationFlatSum c I s G)).im| ≤ normAmp z * halfNorm (F-G) := by
  let δ : Profile := fun j => deriv (Canonical.FlatCone.profile c modes z U j)
  let y := stationFlatSum c I s G
  have hTest (t : Finset ModeIndex) (H : Profile) (hH : smoothList H (Ioo 0 B))
      (ht : Function.support H ⊆ ↑t) :
      |∑ j ∈ t, ∫ r in Ioc 0 B, δ j r * H j r| ≤ Real.sqrt c.hbar * normAmp z * halfNorm H := by
    obtain ⟨hv,_,hn,_⟩ := stationFlat_core c I hb hH ht
    unfold δ
    rw [stationFlat_core_flux hz hU t hH,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_assoc,← hn]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (pair_bound hz.1 hv))
      (Real.sqrt_nonneg _)
  have hSmooth : HasSum (fun j => ∫ r in Ioc 0 B, δ j r * G j r)
      (Real.sqrt c.hbar * (pairAmp z y).im) := by
    unfold y
    rw [← stationFlat_core_flux hz hU s hG]
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    have he : G j = 0 := Function.notMem_support.mp fun h => hj (hs h)
    simp [he]
  have hG' : energyDomain false B G := faceEnergyDomain_smooth hb hG
  have hSum : HasSum (fun j => ∫ r in Ioc 0 B, δ j r * (F-G) j r)
      (Real.sqrt c.hbar * ((pairAmp z f).im - (pairAmp z y).im)) := by
    rw [mul_sub]
    refine (hPair.sub hSmooth).congr_fun fun j => ?_
    rw [← integral_sub (stationFlat_mode_pairing hb (hd j) hF j).1
      (stationFlat_mode_pairing hb (hd j) hG' j).1]
    simp only [δ,Pi.sub_apply,mul_sub]
  have h := stationFlat_flux_bound hb
    (mul_nonneg (Real.sqrt_nonneg c.hbar) (show 0 ≤ normAmp z from Real.sqrt_nonneg _))
    hd hTest (faceEnergy_sub hb hF hG') hSum
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_assoc] at h
  exact le_of_mul_le_mul_left h (Real.sqrt_pos.mpr c.quantum)

end QG.Scalar.Measurements.Stations
