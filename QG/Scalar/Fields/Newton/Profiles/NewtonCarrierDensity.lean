import QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

/-! Uniform radial energy mass on sets of small reference measure. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition
open QG.Canonical.RadialDelay (legEnergy)
open private annulus_indicator_valid annulus_indicator_contracts
  from QG.Scalar.Fields.Newton.Spin.NewtonAnnulusStability
open private window_weight_pair energy_annuli_density_norm from QG.Scalar.Fields.Newton.Profiles.NewtonEnergyAnnuli

set_option autoImplicit false

/-- The radial pushforward of the reference energy-coordinate density is
atomless and controls energy mass uniformly on a small amplitude ball. -/
theorem newton_carrier_density (c : Constants) {p : Amp} (hp : Amplitude p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ NullSingletonClass μ ∧
      ∃ r > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ s : Set ℝ, MeasurableSet s → μ.real s ≤ δ →
        ∀ {f : Amp}, Amplitude (toEnergy c f) → normAmp (toEnergy c f - p) ≤ r →
          (pairAmp f (weightAmp (fun k => s.indicator id (legEnergy c k)) f)).re ≤ ε := by
  classical
  let E := legEnergy c
  have hE : Measurable E := by
    change Measurable (fun k : Space3 => c.hbar * ‖k‖ / c.mass)
    fun_prop
  have hMass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  let ρ : Space3 → ℝ≥0∞ := fun k => ENNReal.ofReal (ScalarModel.sq p k)
  let ν := volume.withDensity ρ
  let μ := ν.map E
  have hInt : Integrable (ScalarModel.sq p) volume :=
    integrable_finsetSum _ fun j _ => sqInt (hp.1 j)
  have hν : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hInt.hasFiniteIntegral
  have hμ : IsFiniteMeasure μ := ν.isFiniteMeasure_map E
  have hNull : NullSingletonClass μ := by
    refine ⟨fun e => ?_⟩
    rw [show μ = ν.map E from rfl, Measure.map_apply hE (measurableSet_singleton e)]
    apply withDensity_absolutelyContinuous volume ρ
    rw [show E ⁻¹' {e} = Metric.sphere (0 : Space3) (e * c.mass / c.hbar) by
      ext k
      simp only [mem_preimage, mem_singleton_iff, Metric.mem_sphere, dist_zero_right, E, legEnergy]
      rw [div_eq_iff hMass.ne', eq_div_iff c.quantum.ne', mul_comm c.hbar]]
    exact Measure.addHaar_sphere volume 0 _
  let δ := ε * c.mass / 4
  let r := Real.sqrt δ
  have hδ : 0 < δ := div_pos (mul_pos hε hMass) (by norm_num)
  have hr : 0 < r := Real.sqrt_pos.2 hδ
  refine ⟨μ, hμ, hNull, r, hr, δ, hδ, ?_⟩
  intro s hs hSmall f hf hNear
  let A := E ⁻¹' s
  have hA : MeasurableSet A := hE hs
  let y := toEnergy c f
  have hpA : Amplitude (A.indicator p) := annulus_indicator_valid hA hp
  have hyA : Amplitude (A.indicator y) := annulus_indicator_valid hA hf
  have hMask (b : Amp) (k : Space3) :
      ScalarModel.sq (A.indicator b) k = A.indicator (ScalarModel.sq b) k := by
    by_cases hk : k ∈ A <;> simp [ScalarModel.sq, hk]
  have hReference : μ.real s = normAmp (A.indicator p)^2 := by
    rw [measureReal_def, show μ = ν.map E from rfl, Measure.map_apply hE hs,
      show ν = volume.withDensity ρ from rfl, withDensity_apply _ hA]
    change (∫⁻ k in A, ENNReal.ofReal (ScalarModel.sq p k)).toReal = _
    have hNonneg (k : Space3) : 0 ≤ ScalarModel.sq p k :=
      Finset.sum_nonneg fun j _ => sq_nonneg ‖p k j‖
    have hAInt : IntegrableOn (ScalarModel.sq p) A := hInt.integrableOn
    rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hNonneg) hAInt.aestronglyMeasurable,
      ← integral_indicator hA, ← energy_annuli_density_norm _ hpA]
    exact integral_congr_ae (ae_of_all _ fun k => (hMask p k).symm)
  have hBase : normAmp (A.indicator p) ≤ r := by
    rw [hReference] at hSmall
    have hNonneg : 0 ≤ normAmp (A.indicator p) := Real.sqrt_nonneg _
    simpa only [r, Real.sqrt_sq hNonneg] using Real.sqrt_le_sqrt hSmall
  have hDiff : A.indicator y - A.indicator p = A.indicator (y - p) := by
    funext k
    by_cases hk : k ∈ A <;> simp [hk, Pi.sub_apply]
  have hMasked : normAmp (A.indicator y - A.indicator p) ≤ r := by
    rw [hDiff]
    exact (annulus_indicator_contracts hA (amplitude_sub hf hp)).trans hNear
  have hTriangle :
      normAmp (A.indicator y) ≤ normAmp (A.indicator y - A.indicator p) + normAmp (A.indicator p) := by
    rw [← ampLp_norm hyA, ← ampLp_norm hpA, ← ampLp_norm (amplitude_sub hyA hpA),
      ampLp_sub hyA hpA]
    calc
      _ = ‖(ampLp (A.indicator y) - ampLp (A.indicator p)) + ampLp (A.indicator p)‖ := by
        rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hNorm : normAmp (A.indicator y) ≤ r + r := hTriangle.trans (add_le_add hMasked hBase)
  have hSq (k : Space3) : ScalarModel.sq y k = (c.hbar * ‖k‖) * ScalarModel.sq f k := by
    have hFreq : 0 ≤ c.hbar * ‖k‖ := mul_nonneg c.quantum.le (norm_nonneg k)
    simp only [y, toEnergy, weightedAmp, ScalarModel.sq, Pi.smul_apply, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hFreq, Finset.mul_sum]
  have hEnergy :
      (pairAmp f (weightAmp (fun k => s.indicator id (legEnergy c k)) f)).re =
        normAmp (A.indicator y)^2 / c.mass := by
    rw [window_weight_pair, ← energy_annuli_density_norm _ hyA, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    change s.indicator id (E k) * ScalarModel.sq f k = ScalarModel.sq (A.indicator y) k / c.mass
    rw [hMask y k]
    by_cases hk : E k ∈ s
    · have hkA : k ∈ A := hk
      rw [indicator_of_mem hk, indicator_of_mem hkA, hSq]
      change (c.hbar * ‖k‖ / c.mass) * ScalarModel.sq f k = _
      ring
    · have hkA : k ∉ A := hk
      rw [indicator_of_notMem hk, indicator_of_notMem hkA, zero_mul, zero_div]
  rw [hEnergy]
  apply (div_le_iff₀ hMass).mpr
  calc
    _ ≤ (r + r)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hNorm 2
    _ = ε * c.mass := by
      rw [← two_mul, mul_pow, show r^2 = δ from Real.sq_sqrt hδ.le]
      unfold δ
      ring

end QG.Scalar.Fields
