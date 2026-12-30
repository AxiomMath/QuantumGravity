import QG.Scalar.Scattering.Collision.Mixed.MixedFibrePairing

/-! Uniform fixed-total variation of the quartic form over finite count cores. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

private theorem sum_half_power_mul_le (S : Finset ℕ) (F G : ℕ → ℝ≥0∞) :
    (∑ n ∈ S, F n ^ (1/2 : ℝ) * G n ^ (1/2 : ℝ)) ≤
      (∑ n ∈ S, F n) ^ (1/2 : ℝ) * (∑ n ∈ S, G n) ^ (1/2 : ℝ) := by
  let f (n : S) := F n ^ (1/2 : ℝ)
  let g (n : S) := G n ^ (1/2 : ℝ)
  have h2 : (2 : ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure S) h2
    ((measurable_of_countable f).aemeasurable) ((measurable_of_countable g).aemeasurable)
  simp only [lintegral_count, tsum_fintype, Pi.mul_apply, ← ENNReal.rpow_mul, f, g,
    show (1/2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, Finset.univ_eq_attach] at h
  rw [Finset.sum_attach S (fun n => F n ^ (1/2 : ℝ) * G n ^ (1/2 : ℝ)),
    Finset.sum_attach S F, Finset.sum_attach S G] at h
  exact h

/-- The finite-count core bound for the entire number-preserving variation,
with the same constant for every count cutoff. -/
theorem trialPairFibreCore_bound (A : CollisionData) (c : Constants) :
    ∃ K ≥ (0 : ℝ), ∀ {P : Four}, P ∈ futureCone →
      ∀ (β γ : ℝ → ℝ), Measurable β → Measurable γ → ∀ {D T : ℝ}, 0 ≤ D →
      c.G * invariantMass P ^ 2 / c.hbar ≤ T →
      (∀ s ∈ Ioc (0 : ℝ) T, |β s - γ s| ≤ D * s ^ (3/2 : ℝ)) →
      ∀ (S : Finset ℕ) (u v : ∀ n, Sector (2+n)),
      (∀ n a, Measurable (fun q => u n q a)) → (∀ n a, Measurable (fun q => v n q a)) →
      (∀ n (σ : Equiv.Perm (Fin (2+n))) q a, u n (q ∘ σ) (a ∘ σ) = u n q a) →
      (∀ n (σ : Equiv.Perm (Fin (2+n))) q a, v n (q ∘ σ) (a ∘ σ) = v n q a) →
      let t := c.G * invariantMass P ^ 2 / c.hbar
      let C := ENNReal.ofReal (K * (D * t ^ (5/2 : ℝ)))
      ‖∑ n ∈ S, trialPairFibreForm A c β γ P (u n) (v n)‖ₑ ≤
        C * (∑ n ∈ S, ∫⁻ q, mixedFibreDensity (u n) q ∂occupationFibreMeasure n P) ^ (1/2 : ℝ) *
          (∑ n ∈ S, ∫⁻ q, mixedFibreDensity (v n) q ∂occupationFibreMeasure n P) ^ (1/2 : ℝ) := by
  obtain ⟨K, hK, h⟩ := trialPairFibreForm_bound A c
  refine ⟨K, hK, ?_⟩
  intro P hP β γ hβ hγ D T hD hT hprofile S u v hu hv husym hvsym t C
  let F (n : ℕ) := ∫⁻ q, mixedFibreDensity (u n) q ∂occupationFibreMeasure n P
  let G (n : ℕ) := ∫⁻ q, mixedFibreDensity (v n) q ∂occupationFibreMeasure n P
  calc
    _ ≤ ∑ n ∈ S, ‖trialPairFibreForm A c β γ P (u n) (v n)‖ₑ := enorm_sum_le _ _
    _ ≤ ∑ n ∈ S, C * F n ^ (1/2 : ℝ) * G n ^ (1/2 : ℝ) :=
      Finset.sum_le_sum fun n _ => h hP β γ hβ hγ hD hT hprofile (u n) (v n)
        (hu n) (hv n) (husym n) (hvsym n)
    _ ≤ _ := by
      simp only [mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_half_power_mul_le S F G) (by positivity)

end QG.Scalar.Scattering
