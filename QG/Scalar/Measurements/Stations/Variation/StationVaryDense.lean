import QG.Boson.Cyclic
import QG.Canonical.CarrierLabels
import QG.Scalar.Geometry.Flow.AmplitudeCore
import QG.Scalar.Geometry.Dirichlet.SpectralLoad

/-! Approximation by smooth energy data in the ordinary and weighted amplitude norms. -/

open Filter MeasureTheory QG.ScalarModel QG.Boson
open scoped Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Scalar.Geometry (weighted_amplitude_of_X)
open QG.Scalar.Fields (energy_toAmp_ae)
open private amplitude_congr norm_congr from QG.Scalar.Geometry.Flow.Composition
open private weightedAmp_X from QG.Scalar.Geometry.Dirichlet.SpectralLoad

theorem stationVary_dense (c : Constants) {b : ℝ} (hb : 0 ≤ b)
    {a : Amp} (ha : Amplitude a) (hg : Amplitude (weightedAmp a (fun p => 1+b*‖p‖))) :
    ∃ v : ℕ → Amp, (∀ n, Geometry.AmpCore c (v n)) ∧
      (∀ n, Amplitude (weightedAmp (toAmp c (v n)) (fun p => 1+b*‖p‖))) ∧
      Tendsto (fun n => ampLp (toAmp c (v n))) atTop (𝓝 (ampLp a)) ∧
      Tendsto (fun n => ampLp (weightedAmp (toAmp c (v n)) (fun p => 1+b*‖p‖)))
        atTop (𝓝 (ampLp (weightedAmp a (fun p => 1+b*‖p‖)))) := by
  let w (p : Space3) := 1+b*‖p‖
  let inverseWeight (p : Space3) := (w p)⁻¹
  have hw (p : Space3) : 1 ≤ w p := le_add_of_nonneg_right (mul_nonneg hb (norm_nonneg p))
  have hPos (p : Space3) : 0 < w p := zero_lt_one.trans_le (hw p)
  have hMeas : Measurable inverseWeight := by
    dsimp only [inverseWeight, w]
    fun_prop
  have hAbs (p : Space3) : |inverseWeight p| ≤ 1 := by
    dsimp only [inverseWeight]
    rw [abs_of_nonneg (inv_nonneg.mpr (hPos p).le)]
    exact inv_le_one_of_one_le₀ (hw p)
  have hInverse {f : Amp} (hf : Amplitude f) :
      Amplitude (weightedAmp f inverseWeight) ∧ normAmp (weightedAmp f inverseWeight) ≤ normAmp f := by
    have hZero : xWeight 0 f = f := by
      funext p
      simp only [xWeight, weightedAmp, pow_zero, one_smul]
    have hX : X 0 f := by simpa only [X, hZero] using hf
    simpa only [xNorm, hZero, one_mul] using
      weighted_amplitude_of_X hX hMeas (B := 1) (fun p => by simpa only [pow_zero, mul_one] using hAbs p)
  have hWeightCancel (f : Amp) : weightedAmp (weightedAmp f inverseWeight) w = f := by
    funext p
    simp only [weightedAmp, smul_smul, inverseWeight, mul_inv_cancel₀ (hPos p).ne', one_smul]
  have hInverseCancel (f : Amp) : weightedAmp (weightedAmp f w) inverseWeight = f := by
    funext p
    simp only [weightedAmp, smul_smul, inverseWeight, inv_mul_cancel₀ (hPos p).ne', one_smul]
  let g := weightedAmp a w
  obtain ⟨z, hz⟩ := label_approx c.quantum (show Amplitude g from hg)
  let u (n : ℕ) := amplitude c.hbar (z n)
  let v (n : ℕ) := weightedAmp (energyData c (z n)) inverseWeight
  have hU (n : ℕ) : Amplitude (u n) := amplitude_valid c.quantum (z n)
  have hSmooth (n : ℕ) : SmoothEnergy (v n) := fun m =>
    weightedAmp_X (QG.Canonical.CarrierLabels.smoothLabels c (z n) m) hMeas hAbs
  have hOrdinary (n : ℕ) : toAmp c (v n) =ᵐ[volume] weightedAmp (u n) inverseWeight := by
    filter_upwards [energy_toAmp_ae c (z n)] with p hp
    simp only [toAmp, weightedAmp] at hp
    simp only [v, u, toAmp, weightedAmp]
    rw [smul_comm, hp]
  have hValid (n : ℕ) : Amplitude (toAmp c (v n)) :=
    amplitude_congr (hOrdinary n).symm (hInverse (hU n)).1
  have hWeighted (n : ℕ) : weightedAmp (toAmp c (v n)) w =ᵐ[volume] u n := by
    filter_upwards [hOrdinary n] with p hp
    change w p • toAmp c (v n) p = u n p
    rw [hp]
    exact congrFun (hWeightCancel (u n)) p
  have hWeightedValid (n : ℕ) : Amplitude (weightedAmp (toAmp c (v n)) w) :=
    amplitude_congr (hWeighted n).symm (hU n)
  have hOrdinaryLimit : Tendsto (fun n => normAmp (toAmp c (v n) - a)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) ((ampLp_tendsto hU hg).mp hz)
    have hError : toAmp c (v n) - a =ᵐ[volume] weightedAmp (u n - g) inverseWeight := by
      filter_upwards [hOrdinary n] with p hp
      change toAmp c (v n) p - a p = inverseWeight p • (u n p - g p)
      rw [hp, smul_sub]
      exact congrArg (fun x => inverseWeight p • u n p - x) (congrFun (hInverseCancel a) p).symm
    rw [norm_congr hError]
    exact (hInverse (amplitude_sub (hU n) hg)).2
  exact ⟨v, fun n => ⟨hSmooth n, hValid n⟩, hWeightedValid, (ampLp_tendsto hValid ha).mpr hOrdinaryLimit,
    hz.congr fun n => (ampLp_congr (hWeightedValid n) (hU n) (hWeighted n)).symm⟩

end QG.Scalar.Measurements.Stations
