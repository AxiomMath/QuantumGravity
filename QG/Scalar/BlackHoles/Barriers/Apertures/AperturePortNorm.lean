import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureFlightEnergy
import QG.Scalar.BlackHoles.Evaporation.Observations.EarGram
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Exact auxiliary-port and physical angular-mode normalizations. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.Canonical.ReleasedColumn
open scoped Classical ComplexConjugate

namespace QG.Scalar.Barriers

/-- The logarithmic coordinate on an auxiliary port preserves the full-line
wave Gram pairing, including the relative complex phase. -/
theorem aperture_auxiliaryWave_pair (f g : Wave) :
    waveGram (auxiliaryWave f) (auxiliaryWave g) = ∫ x, conj (f x) * g x := by
  calc
    _ = ∫ k in Ioi (0 : ℝ), k⁻¹ • (conj (f (Real.log k)) * g (Real.log k)) := by
      unfold waveGram
      apply setIntegral_congr_fun measurableSet_Ioi
      intro k hk
      have hk' : 0 < k := hk
      simp only [auxiliaryWave, ite_eq_left hk', map_div₀, Complex.conj_ofReal]
      rw [div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt hk'.le,
        Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
    _ = _ := integral_comp_log_Ioi_zero (fun x => conj (f x) * g x)

private theorem aperture_wave_self_integral (g : Wave) :
    (∫ x, conj (g x) * g x : ℂ) = (apertureWaveEnergy g : ℂ) := by
  simp_rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, integral_complex_ofReal]
  rfl

theorem aperture_auxiliaryWave_energy (g : Wave) :
    (waveGram (auxiliaryWave g) (auxiliaryWave g)).re = apertureWaveEnergy g := by
  rw [aperture_auxiliaryWave_pair, aperture_wave_self_integral, Complex.ofReal_re]

/-- The physical dilation of the travelling port and the auxiliary
logarithmic coordinates implement the actual same-mode Gram entries. -/
theorem aperture_armMode_pair {c : Constants} (H : Harmonics) (i j : ModeIndex)
    {l : Tag} (hM : 0 < M l) (f g : Fin 5 → Wave) (a : Fin 5) :
    pairAmp (armMode (c := c) H i l f a) (armMode (c := c) H j l g a) =
      if i = j then
        if a = 0 then waveGram (f a) (g a) else ∫ x, conj (f a x) * g a x
      else 0 := by
  by_cases ha : a = 0
  · have hl : 0 < length c (M l) := mul_pos hM (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))
    simp only [armMode, ha, ite_true, radialMode, QG.Boson.dilate_pair hl, QG.Scalar.Evaporation.mode_pair]
  · simp only [armMode, ha, ite_false, QG.Scalar.Evaporation.mode_pair, aperture_auxiliaryWave_pair]

/-- Each canonical outgoing arm has the full-line norm of its wave when
the travelling wave vanishes outside positive frequencies. -/
theorem aperture_armMode_norm_sq {c : Constants} (H : Harmonics) (i : ModeIndex)
    {l : Tag} (hM : 0 < M l) (g : Fin 5 → Wave)
    (hg : ∀ k, k ∉ Ioi (0 : ℝ) → g 0 k = 0) (a : Fin 5) :
    normAmp (armMode (c := c) H i l g a)^2 = apertureWaveEnergy (g a) := by
  rw [normAmp, aperture_armMode_pair H i i hM g g a, ite_eq_left rfl]
  have hE : 0 ≤ apertureWaveEnergy (g a) := integral_nonneg fun _ => sq_nonneg _
  by_cases ha : a = 0
  · subst a
    have hhalf : waveGram (g 0) (g 0) = ∫ x, conj (g 0 x) * g 0 x := by
      exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun k hk => by simp [hg k hk])
    rw [ite_eq_left rfl, hhalf, aperture_wave_self_integral, Complex.ofReal_re, Real.sq_sqrt hE]
  · rw [ite_eq_right ha, aperture_wave_self_integral, Complex.ofReal_re, Real.sq_sqrt hE]

variable {F : Barrier} {E : QG.Canonical.Aperture.Family F} {l : Tag} {s : Schedule}
  {b : QG.Canonical.Aperture.Travel E s}

/-- Lossless propagation preserves the total squared norm of the five
canonical outgoing amplitude rows. -/
theorem aperture_flight_armMode_norm_sq {c : Constants}
    (H : Harmonics) (i : ModeIndex) (L : QG.Canonical.BH.Labelled E l)
    (y : QG.Canonical.Aperture.Optics b l) (hM : 0 < M l) {D T : Set ℝ}
    (hD : MeasurableSet D) (hT : MeasurableSet T) (hTpos : T ⊆ Ioi (0 : ℝ))
    (hy : QG.Canonical.Aperture.lossless y) {u : ℝ}
    (hu : workingAge l u) {g : Wave} (hg : MemLp g 2 volume) :
    (∑ a : Fin 5, normAmp (armMode (c := c) H i l (flightWaves L y D T u g) a)^2) =
      apertureWaveEnergy g := by
  rw [← aperture_flight_energy L y hD hT hy hu hg]
  apply Finset.sum_congr rfl
  intro a _
  apply aperture_armMode_norm_sq H i hM
  intro k hk
  have hkT : k ∉ T := fun h => hk (hTpos h)
  simp [flightWaves, frequencyCut, hkT]

theorem aperture_prompt_armMode_norm_sq {c : Constants}
    (H : Harmonics) (i : ModeIndex) (y : QG.Canonical.Aperture.Optics b l)
    (hM : 0 < M l) {T : Set ℝ} (hT : MeasurableSet T) (hTpos : T ⊆ Ioi (0 : ℝ))
    (hy : QG.Canonical.Aperture.lossless y) {u : ℝ}
    (hu : workingAge l u) {g : Wave} (hg : MemLp g 2 volume) :
    (∑ a : Fin 5, normAmp (armMode (c := c) H i l (promptWaves y T u g) a)^2) =
      apertureWaveEnergy g := by
  rw [← aperture_prompt_energy y hT hy hu hg]
  apply Finset.sum_congr rfl
  intro a _
  apply aperture_armMode_norm_sq H i hM
  intro k hk
  have hkT : k ∉ T := fun h => hk (hTpos h)
  simp [promptWaves, frequencyCut, hkT]

end QG.Scalar.Barriers
