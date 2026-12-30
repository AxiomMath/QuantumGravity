import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatSpace
import QG.Scalar.Measurements.Stations.QuantumFields.StationFlatTest

/-! Complete both marked Fourier norms on the same incident representative. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Classical Topology InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory Fields
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 1350000

variable {c : Constants} {B : ℝ} {F : Profile} {f : Amp}

/-- The marked Fourier synthesis of the finite approximants converges in
both norms. Annular duality identifies the unweighted limit first, then
closedness identifies the energy limit on that exact amplitude. -/
theorem stationFlat_synthesis_of_flux (I : Band) (hb : 0 < B)
    (hF : energyDomain false B F) (hf : Amplitude f)
    (hFlux : ∀ z, Annular z → ∃ U, Canonical.FlatCone.RaysAt c I z U ∧
      (∀ j, IntegrableOn (deriv (Canonical.FlatCone.profile c modes z U j)) (Ioc 0 B)) ∧
      HasSum (fun j => ∫ r in Ioc 0 B, deriv (Canonical.FlatCone.profile c modes z U j) r * F j r)
        (Real.sqrt c.hbar * (pairAmp z f).im)) :
    (normAmp f = halfNorm F ∧ Amplitude (toEnergy c f) ∧
      normAmp (toEnergy c f)^2 = c.hbar/2 * (energyForm false B F).toReal) ∧
      ∀ ζ : ℂ, ζ • faceOneBodyOfAmp f hf ∈ stationFlatSpace c I B ζ := by
  obtain ⟨G,s,hG,hs,hE⟩ := stationFlat_core_approx hb hF
  have hD (n : ℕ) : energyDomain false B (G n) := faceEnergyDomain_smooth hb (hG n)
  have hH := faceHalf_of_energy_tendsto hb hF hD hE
  let y (n : ℕ) := stationFlatSum c I (s n) (G n)
  have hCore (n : ℕ) := stationFlat_core c I hb (hG n) (hs n)
  have hy (n : ℕ) : Amplitude (y n) := (hCore n).1
  have hw (n : ℕ) : Amplitude (toEnergy c (y n)) := (hCore n).2.1
  have hDist (m n : ℕ) := stationFlat_core_dist c I hb (hG m) (hs m) (hG n) (hs n)
  have hA (m n : ℕ) : dist (ampLp (y m)) (ampLp (y n)) ≤
      1 * dist (faceHalf (hD m).1) (faceHalf (hD n).1) := by
    rw [one_mul,faceHalf_dist]
    exact (hDist m n).1.le
  have hq : 0 < c.hbar / 2 := half_pos c.quantum
  have hB (m n : ℕ) : dist (ampLp (toEnergy c (y m))) (ampLp (toEnergy c (y n))) ≤
      Real.sqrt (c.hbar/2) * dist (faceEnergy (hD m)) (faceEnergy (hD n)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hq.le,faceEnergy_dist_sq hb]
    exact (hDist m n).2.le
  obtain ⟨a,ha⟩ := faceLimit_of_dist hH one_pos hA
  have hScreen : a ∈ screenSpace :=
    screen_closed.mem_of_tendsto ha (Eventually.of_forall fun n => ampLp_mem_screenSpace (hy n))
  let g := frameRep a
  have hg : Amplitude g := screen_valid ⟨a,hScreen⟩
  have hga : ampLp g = a := screen_rep ⟨a,hScreen⟩
  have hfg : f =ᵐ[volume] g := by
    refine amplitude_eq_of_annular_im hf hg fun z hz => ?_
    obtain ⟨U,hU,hd,hPair⟩ := hFlux z hz
    have h₁ : Tendsto (fun n => (pairAmp z (y n)).im) atTop (𝓝 (pairAmp z f).im) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have ht := (hH.dist (tendsto_const_nhds (x := faceHalf hF.1))).const_mul (normAmp z)
      rw [dist_self,mul_zero] at ht
      apply squeeze_zero (fun _ => dist_nonneg) _ ht
      intro n
      rw [dist_comm,Real.dist_eq,dist_comm,faceHalf_dist]
      exact stationFlat_pair_error hb hz hU hF hd hPair (s n) (hG n) (hs n)
    have h₂ : Tendsto (fun n => pairAmp z (y n)) atTop (𝓝 (pairAmp z g)) := by
      rw [← ampLp_inner hz.1 hg,hga]
      exact ((tendsto_const_nhds (x := ampLp z)).inner (𝕜 := ℂ) ha).congr
        (fun n => ampLp_inner hz.1 (hy n))
    exact tendsto_nhds_unique h₁ ((Complex.continuous_im.tendsto _).comp h₂)
  have hfa : ampLp f = a := (ampLp_congr hf hg hfg).trans hga
  have ht : Tendsto (fun n => ampLp (y n)) atTop (𝓝 (ampLp f)) := hfa.symm ▸ ha
  obtain ⟨v,hv⟩ := faceLimit_of_dist hE (Real.sqrt_pos.mpr hq) hB
  obtain ⟨hW,hv'⟩ := faceWeight_closed (fun k => Real.sqrt (c.hbar * ‖k‖)) hy hf hw ht hv
  change Amplitude (toEnergy c f) at hW
  change ampLp (toEnergy c f) = v at hv'
  refine ⟨⟨?_,hW,?_⟩,fun ζ => stationFlatSpace_mem_of_tendsto c I B ζ hf hG hs ht⟩
  · rw [← ampLp_norm hf,← faceHalf_norm hF.1]
    exact tendsto_nhds_unique_of_eventuallyEq ht.norm hH.norm (Eventually.of_forall fun n => by
      change ‖ampLp (y n)‖ = ‖faceHalf (hD n).1‖
      rw [ampLp_norm (hy n),faceHalf_norm]
      exact (hCore n).2.2.1)
  · rw [← ampLp_norm hW,hv',← faceEnergy_norm_sq hF]
    refine tendsto_nhds_unique_of_eventuallyEq (hv.norm.pow 2)
      ((hE.norm.pow 2).const_mul (c.hbar/2)) (Eventually.of_forall fun n => ?_)
    change ‖ampLp (toEnergy c (y n))‖ ^ 2 = c.hbar/2 * ‖faceEnergy (hD n)‖ ^ 2
    rw [ampLp_norm (hw n),faceEnergy_norm_sq]
    exact (hCore n).2.2.2

/-- The two physical norms on the same incident amplitude. -/
theorem stationFlat_norms_of_flux (I : Band) (hb : 0 < B)
    (hF : energyDomain false B F) (hf : Amplitude f)
    (hFlux : ∀ z, Annular z → ∃ U, Canonical.FlatCone.RaysAt c I z U ∧
      (∀ j, IntegrableOn (deriv (Canonical.FlatCone.profile c modes z U j)) (Ioc 0 B)) ∧
      HasSum (fun j => ∫ r in Ioc 0 B, deriv (Canonical.FlatCone.profile c modes z U j) r * F j r)
        (Real.sqrt c.hbar * (pairAmp z f).im)) :
    normAmp f = halfNorm F ∧ Amplitude (toEnergy c f) ∧
      normAmp (toEnergy c f)^2 = c.hbar/2 * (energyForm false B F).toReal :=
  (stationFlat_synthesis_of_flux I hb hF hf hFlux).1

end QG.Scalar.Measurements.Stations
