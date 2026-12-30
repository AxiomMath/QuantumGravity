import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialIntegrability
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialGroup

/-! The perturbation estimate on the screened Bose occupation Hilbert sum. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Spectral

/-- On the physical Hilbert sum the finite-count wave representatives
already have the needed norm and permutation properties. The two graph
cores and physical generator pairings are the remaining inputs. -/
theorem trialOccupationGroup_sub_le (A : CollisionData) (c : Constants) :
    ∃ K ≥ (0 : ℝ), ∀ {P : Four} (hP : P ∈ futureCone),
      ∀ (β γ : ℝ → ℝ), Measurable β → Measurable γ → ∀ {d T₀ : ℝ}, 0 ≤ d →
      c.G * invariantMass P ^ 2 / c.hbar ≤ T₀ →
      (∀ s ∈ Ioc (0 : ℝ) T₀, |β s - γ s| ≤ d * s ^ (3/2 : ℝ)) →
      let H := fixedTotalOccupationSumHilbert P hP
      let D := fixedTotalFiniteOccupations P hP
      ∀ {S T : Spectrum H} (G G' : BoundedInteraction.Group H),
      Stone S G.U → Stone T G'.U →
      ∀ (hDS : D ≤ S.operator.domain) (hDT : D ≤ T.operator.domain),
      IsGraphCore S.operator D → IsGraphCore T.operator D →
      (∀ u v : D, ∃ N,
        ⟪(v : H.E), S.operator ⟨u, hDS u.property⟩⟫_ℂ =
          fixedTotalLiftElement (trialPrescribedBlock A c γ) P N
            (fixedTotalOccupationSumWave u.val) (fixedTotalOccupationSumWave v.val) ∧
        ⟪(v : H.E), T.operator ⟨u, hDT u.property⟩⟫_ℂ =
          fixedTotalLiftElement (trialPrescribedBlock A c β) P N
            (fixedTotalOccupationSumWave u.val) (fixedTotalOccupationSumWave v.val) ∧
        FixedTotalTrialQuarticIntegrable (trialPrescribedBlock A c β) P
          (fixedTotalOccupationSumWave u.val) (fixedTotalOccupationSumWave v.val) ∧
        FixedTotalTrialQuarticIntegrable (trialPrescribedBlock A c γ) P
          (fixedTotalOccupationSumWave u.val) (fixedTotalOccupationSumWave v.val)) →
      let t := c.G * invariantMass P ^ 2 / c.hbar
      let C := K * (d * t ^ (5/2 : ℝ))
      ∃ B : Op H, IsSelfAdjoint B ∧ ‖B‖ ≤ C ∧
        (∀ v w, Graph T.operator v w ↔ Graph S.operator v (w - B v)) ∧
        (∀ s v, ‖G'.U s v - G.U s v‖ ≤ |s| * C * ‖v‖) := by
  obtain ⟨K,hK,h⟩ := trialFullFibreGroup_sub_le A c
  refine ⟨K,hK,?_⟩
  intro P hP β γ hβ hγ d T₀ hd hT₀ hprofile H D S T G G' hG hG' hDS hDT hS hT hpair
  refine h hP β γ hβ hγ hd hT₀ hprofile G G' hG hG' D
    (dense_fixedTotalFiniteOccupations P hP) hDS hDT hS hT
    (fun u => fixedTotalOccupationSumWave u.val) ?_ ?_ ?_ hpair
  · intro u n i
    exact measurable_fixedTotalOccupationWave (show fixedTotalOccupation n P hP from u.val n) i
  · intro u n σ q i
    exact fixedTotalOccupationWave_perm (show fixedTotalOccupation n P hP from u.val n) σ q i
  · intro u N
    exact fixedTotalOccupationSumWave_norm u.val N

/-- A bounded profile supplies the quartic integrability required by the
group comparison. The two operators are identified by their finite-count
pairings on the common graph core. -/
theorem trialOccupationGroup_sub_le_of_bounded_profiles (A : CollisionData) (c : Constants) :
    ∃ K ≥ (0 : ℝ), ∀ {P : Four} (hP : P ∈ futureCone),
      ∀ (β γ : ℝ → ℝ), Measurable β → Measurable γ →
      (∃ B : ℝ, ∀ t > 0, |β t| ≤ B) → (∃ B : ℝ, ∀ t > 0, |γ t| ≤ B) →
      ∀ {d T₀ : ℝ}, 0 ≤ d → c.G * invariantMass P ^ 2 / c.hbar ≤ T₀ →
      (∀ s ∈ Ioc (0 : ℝ) T₀, |β s - γ s| ≤ d * s ^ (3/2 : ℝ)) →
      let H := fixedTotalOccupationSumHilbert P hP
      let D := fixedTotalFiniteOccupations P hP
      ∀ {S T : Spectrum H} (G G' : BoundedInteraction.Group H),
      Stone S G.U → Stone T G'.U →
      ∀ (hDS : D ≤ S.operator.domain) (hDT : D ≤ T.operator.domain),
      IsGraphCore S.operator D → IsGraphCore T.operator D →
      (∀ u v : D, ∃ N,
        ⟪(v : H.E), S.operator ⟨u, hDS u.property⟩⟫_ℂ =
          fixedTotalLiftElement (trialPrescribedBlock A c γ) P N
            (fixedTotalOccupationSumWave u.val) (fixedTotalOccupationSumWave v.val) ∧
        ⟪(v : H.E), T.operator ⟨u, hDT u.property⟩⟫_ℂ =
          fixedTotalLiftElement (trialPrescribedBlock A c β) P N
            (fixedTotalOccupationSumWave u.val) (fixedTotalOccupationSumWave v.val)) →
      let t := c.G * invariantMass P ^ 2 / c.hbar
      let C := K * (d * t ^ (5/2 : ℝ))
      ∃ B : Op H, IsSelfAdjoint B ∧ ‖B‖ ≤ C ∧
        (∀ v w, Graph T.operator v w ↔ Graph S.operator v (w - B v)) ∧
        (∀ s v, ‖G'.U s v - G.U s v‖ ≤ |s| * C * ‖v‖) := by
  obtain ⟨K, hK, h⟩ := trialOccupationGroup_sub_le A c
  refine ⟨K, hK, ?_⟩
  intro P hP β γ hβ hγ hB hΓ d T₀ hd hT₀ hprofile H D S T G G' hG hG' hDS hDT hS hT hpair
  obtain ⟨_, hB⟩ := hB
  obtain ⟨_, hΓ⟩ := hΓ
  refine h hP β γ hβ hγ hd hT₀ hprofile G G' hG hG' hDS hDT hS hT ?_
  intro u v
  obtain ⟨N, hN, hN'⟩ := hpair u v
  exact ⟨N, hN, hN', fixedTotalTrialQuarticIntegrable_occupation A c β hβ hB u.val v.val,
    fixedTotalTrialQuarticIntegrable_occupation A c γ hγ hΓ u.val v.val⟩

end QG.Scalar.Scattering
