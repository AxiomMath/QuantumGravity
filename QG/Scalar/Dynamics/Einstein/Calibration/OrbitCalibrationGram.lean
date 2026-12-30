import QG.Scalar.Fields.Newton.Spin.NewtonLocalizedPair

/-! The localized calibration pairing for integrable phased Taylor columns. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering
open Fields (waveL2Multiplier_ae)
open private localizedPair from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialNonlinearPosition
open private trialLocalGramMultiplier from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalWeightedGram
open private trialWeightedPairing from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedPolarization
open private trialWeightedPairing_columns from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialWeightedCoefficient
open private fieldRadial_cis_sub from QG.Scalar.Scattering.Transport.FieldRadialRead

set_option autoImplicit false

/-- For the constant input taper, integrability of the phased Taylor columns
suffices for the localized pairing to integrate to their quadratic energy. -/
theorem orbit_calibration_gram {g θ' : Space3 → ℝ} (hg : Measurable g)
    (hθ'm : Measurable θ') (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
    (c : Constants) {f : Amp} (b : Space3) :
    let column := trialTaylorColumn (θ := fun _ => 1)
      hg measurable_const hθ'm (fun _ => by simp) hθ' hS c
    let q (d : Component) (k : Space3) := (f k d * cis ⟪b,k⟫_ℝ) • column d k
    (∀ d : Component, Integrable (q d)) →
      (∀ d e : Component, Integrable (fun z : Space3 × Space3 =>
        cis ⟪b,z.2 - z.1⟫_ℝ * localizedPair c g (fun _ => 1) θ' d e
          (fun k => f k d) (fun k => f k e) z)) ∧
      (∑ d : Component, ∑ e : Component, ∫ z : Space3 × Space3,
        cis ⟪b,z.2 - z.1⟫_ℝ * localizedPair c g (fun _ => 1) θ' d e
          (fun k => f k d) (fun k => f k e) z) =
        (trialFreeColumnEnergy (∑ d : Component, ∫ k : Space3, q d k) : ℂ) := by
  classical
  intro column q hq
  let u (d : Component) := ∫ k, q d k
  let proj (a : Component) : TrialColumnSpace →L[ℂ] Lp ℂ 2 (volume : Measure Space3) :=
    ContinuousLinearMap.proj a
  have hqa (d a : Component) : Integrable (fun k => q d k a) :=
    (proj a).integrable_comp (hq d)
  have hua (d a : Component) : u d a = ∫ k, q d k a :=
    ((proj a).integral_comp_comm (hq d)).symm
  let hw : Measurable (fun _ : Space3 => (1 : ℝ)) := measurable_const
  let hwC : ∀ k : Space3, |(1 : ℝ)| ≤ 1 := fun _ => by simp
  have hM (v : Lp ℂ 2 (volume : Measure Space3)) : trialLocalGramMultiplier hw hwC v = v := by
    apply Lp.ext
    refine (waveL2Multiplier_ae (Complex.continuous_ofReal.measurable.comp hw)
      (fun k => (Complex.norm_real (1 : ℝ)).trans_le (hwC k)) v).mono ?_
    intro k hk
    change (trialLocalGramMultiplier hw hwC v) k = (1 : ℂ) * v k at hk
    simpa only [one_mul] using hk
  have hGram (d e : Component) (k l : Space3) :
      (∑ a : Component, ⟪column d k a, column e l a⟫_ℂ) =
        (Real.sqrt (c.hbar * ‖k‖) : ℂ) * (Real.sqrt (c.hbar * ‖l‖) : ℂ) *
          trialLocalizedGram g (fun _ => 1) θ' k l d e := by
    simpa only [column, trialWeightedPairing, hM, trialLocalizedWeightedGram_one] using
      (trialWeightedPairing_columns hg hw hθ'm (fun _ => by simp) hθ' hS hw hwC c k l d e)
  let K (d e a : Component) (z : Space3 × Space3) := ⟪q d z.1 a, q e z.2 a⟫_ℂ
  have hKi (d e a : Component) : Integrable (K d e a) := by
    have hmajor := (hqa d a).norm.mul_prod (hqa e a).norm
    have hm := (hqa d a).aestronglyMeasurable.comp_fst.inner (𝕜 := ℂ)
      (hqa e a).aestronglyMeasurable.comp_snd
    exact hmajor.mono' hm (ae_of_all _ fun _ => norm_inner_le_norm _ _)
  let L (d e : Component) (z : Space3 × Space3) :=
    cis ⟪b,z.2 - z.1⟫_ℝ * localizedPair c g (fun _ => 1) θ' d e
      (fun k => f k d) (fun k => f k e) z
  have hPoint (d e : Component) (z : Space3 × Space3) :
      (∑ a : Component, K d e a z) = L d e z := by
    simp only [K, q, L, Pi.smul_apply, inner_smul_left, inner_smul_right, ← Finset.mul_sum]
    rw [hGram, localizedPair, inner_sub_right, fieldRadial_cis_sub, Complex.ofReal_mul, map_mul]
    ring
  refine ⟨fun d e => (integrable_finsetSum _ (fun a _ => hKi d e a)).congr
    (ae_of_all _ (hPoint d e)), ?_⟩
  have hPair (d e : Component) :
      (∫ z, L d e z) = ∑ a : Component, ⟪u d a, u e a⟫_ℂ := by
    calc
      _ = ∫ z, ∑ a : Component, K d e a z :=
        integral_congr_ae (ae_of_all _ fun z => (hPoint d e z).symm)
      _ = ∑ a : Component, ∫ z, K d e a z :=
        integral_finsetSum _ (fun a _ => hKi d e a)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        rw [hua d a, hua e a, Measure.volume_eq_prod, integral_prod _ (hKi d e a)]
        simp_rw [K, integral_inner (hqa e a)]
        rw [← inner_conj_symm (∫ k, q d k a) (∫ k, q e k a), ← integral_inner (hqa d a),
          ← integral_conj]
        simp only [inner_conj_symm]
  change (∑ d : Component, ∑ e : Component, ∫ z, L d e z) =
    (trialFreeColumnEnergy (∑ d : Component, u d) : ℂ)
  calc
    _ = ∑ d : Component, ∑ e : Component, ∑ a : Component, ⟪u d a, u e a⟫_ℂ := by
      simp only [hPair]
    _ = ∑ d : Component, ∑ a : Component, ∑ e : Component, ⟪u d a, u e a⟫_ℂ :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ a : Component, ∑ d : Component, ∑ e : Component, ⟪u d a, u e a⟫_ℂ :=
      Finset.sum_comm
    _ = _ := by
      simp only [trialFreeColumnEnergy, Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro a _
      rw [← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ), sum_inner]
      simp only [inner_sum]

end QG.Scalar.Dynamics.Einstein
