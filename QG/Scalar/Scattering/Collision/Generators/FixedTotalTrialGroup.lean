import QG.Scalar.Scattering.Collision.Occupation.FixedTotalCorePerturbation
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialForm

/-! Signed propagator stability after the fixed-total Wick pairings have
been identified on the common graph core. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel QG.Spectral

/-- The bound used in the mixed adjustment follows on every fixed-total
realization with the indicated physical core pairings and norm control. -/
theorem trialFullFibreGroup_sub_le (A : CollisionData) (c : Constants) :
    ∃ K ≥ (0 : ℝ), ∀ {P : Four}, P ∈ futureCone →
      ∀ (β γ : ℝ → ℝ), Measurable β → Measurable γ → ∀ {d T₀ : ℝ}, 0 ≤ d →
      c.G * invariantMass P ^ 2 / c.hbar ≤ T₀ →
      (∀ s ∈ Ioc (0 : ℝ) T₀, |β s - γ s| ≤ d * s ^ (3/2 : ℝ)) →
      ∀ {H : Hilbert} {S T : Spectrum H} (G G' : BoundedInteraction.Group H),
      Stone S G.U → Stone T G'.U →
      ∀ (D : Submodule ℂ H.E), Dense (D : Set H.E) →
      ∀ (hDS : D ≤ S.operator.domain) (hDT : D ≤ T.operator.domain),
      IsGraphCore S.operator D → IsGraphCore T.operator D →
      ∀ (wave : D → ∀ n, Sector (2+n)),
      (∀ u n i, Measurable (fun q => wave u n q i)) →
      (∀ u n (σ : Equiv.Perm (Fin (2+n))) q i, wave u n (q ∘ σ) (i ∘ σ) = wave u n q i) →
      (∀ u N, (∑ n ∈ Finset.range (N+1), ∫⁻ q, mixedFibreDensity (wave u n) q
        ∂occupationFibreMeasure n P) ≤ ENNReal.ofReal (‖u‖^2)) →
      (∀ u v : D, ∃ N,
        ⟪(v : H.E), S.operator ⟨u, hDS u.property⟩⟫_ℂ =
          fixedTotalLiftElement (trialPrescribedBlock A c γ) P N (wave u) (wave v) ∧
        ⟪(v : H.E), T.operator ⟨u, hDT u.property⟩⟫_ℂ =
          fixedTotalLiftElement (trialPrescribedBlock A c β) P N (wave u) (wave v) ∧
        FixedTotalTrialQuarticIntegrable (trialPrescribedBlock A c β) P (wave u) (wave v) ∧
        FixedTotalTrialQuarticIntegrable (trialPrescribedBlock A c γ) P (wave u) (wave v)) →
      let t := c.G * invariantMass P ^ 2 / c.hbar
      let C := K * (d * t ^ (5/2 : ℝ))
      ∃ B : Op H, IsSelfAdjoint B ∧ ‖B‖ ≤ C ∧
        (∀ v w, Graph T.operator v w ↔ Graph S.operator v (w - B v)) ∧
        (∀ s v, ‖G'.U s v - G.U s v‖ ≤ |s| * C * ‖v‖) := by
  obtain ⟨K,hK,h⟩ := fixedTotalLiftElement_trial_sub_bound A c
  refine ⟨K,hK,?_⟩
  intro P hP β γ hβ hγ d T₀ hd hT₀ hprofile H S T G G' hG hG' D hD hDS hDT hS hT
    wave hwmeas hwsym hwnorm hpair t C
  have ht : 0 ≤ t := div_nonneg (mul_nonneg c.gravity.le (sq_nonneg _)) c.quantum.le
  have hC : 0 ≤ C := mul_nonneg hK (mul_nonneg hd (Real.rpow_nonneg ht _))
  refine fullFibreGroup_sub_le_of_common_core G G' hG hG' D hD hDS hDT hS hT hC (fun u v => ?_)
  obtain ⟨N,hSu,hTu,hiβ,hiγ⟩ := hpair u v
  rw [inner_sub_right, hSu, hTu]
  have he (w : D) : (ENNReal.ofReal (‖w‖ ^ 2)) ^ (1/2 : ℝ) = ENNReal.ofReal ‖w‖ := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  have hf := h hP β γ hβ hγ hd hT₀ hprofile N (wave u) (wave v)
    (hwmeas u) (hwmeas v) (hwsym u) (hwsym v) hiβ hiγ
  dsimp only at hf
  have hb := hf.trans (mul_le_mul'
    (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (hwnorm u N) (by norm_num)))
    (ENNReal.rpow_le_rpow (hwnorm v N) (by norm_num)))
  rw [he u, he v] at hb
  change _ ≤ ENNReal.ofReal C * ENNReal.ofReal ‖u‖ * ENNReal.ofReal ‖v‖ at hb
  have hmul : ENNReal.ofReal (C * ‖u‖ * ‖v‖) =
      ENNReal.ofReal C * ENNReal.ofReal ‖u‖ * ENNReal.ofReal ‖v‖ := by
    rw [ENNReal.ofReal_mul (mul_nonneg hC (norm_nonneg _)), ENNReal.ofReal_mul hC]
  rw [← hmul, ← ofReal_norm] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb

end QG.Scalar.Scattering
