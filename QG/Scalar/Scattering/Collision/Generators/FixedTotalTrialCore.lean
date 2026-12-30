import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOrdinarySum
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPrescription

/-! The full physical trial generator at every future timelike total. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral

open private fixedTotalLiftElement_congr_active from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPrescription
open private trialQuarticBlock_integrable from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCore

private theorem trialQuarticMarked_compressionIntegrable (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : Measurable β) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B)
    (hA : A.ratio = ratio) (hRs : A.Rs ≤ 1/2) {P : Four} (hP : P ∈ futureCone) (N : ℕ) :
    FixedTotalCompressionIntegrable (trialQuarticMarkedBlock A c β) P hP N := by
  obtain ⟨_, _, ho⟩ := exists_fixedTotalOriginalMark_bound A c hA
  obtain ⟨_, _, ha⟩ := exists_fixedTotalAddedMark_bound A c hRs
  have hO := fixedTotalMarked_compressionIntegrable (originalMarkBlock A c)
    (fixedTotalOriginalMark_support A c) (fun n u v => (ho hP n u v).1)
    (fun n u v => (ho hP n u v).2.1) N
  have hA' := fixedTotalMarked_compressionIntegrable (addedMarkBlock A c)
    (fixedTotalAddedMark_support A c) (fun n u v => (ha hP n u v).1)
    (fun n u v => (ha hP n u v).2.1) N
  exact fixedTotalCompressionIntegrable_add _ _ (trialQuarticBlock_integrable A c β hβ hB N)
    (fixedTotalCompressionIntegrable_add _ _ hO hA')

/-- The physical full trial prescription, with both marks and all higher
ordinary blocks, has a self-adjoint generator on the finite-occupation
graph core when the ordinary ceilings lie below a common reserve. -/
theorem exists_trialPrescribed_fixedTotal_graphCore
    (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) →
        ∀ (c : Constants) (β : ℝ → ℝ), Measurable β →
        ∀ {B : ℝ}, (∀ t > 0, |β t| ≤ B) → A.ratio = ratio → A.Rs ≤ 1/2 →
        ∀ {P : Four} (hP : P ∈ futureCone),
        let H := fixedTotalOccupationSumHilbert P hP
        let D := fixedTotalFiniteOccupations P hP
        let M := trialPrescribedBlock A c β
        (∀ N, FixedTotalCompressionIntegrable M P hP N) ∧
          ∃ T : PartialOp H, IsSelfAdjoint T ∧ IsGraphCore T D ∧
            ∃ hD : D ≤ T.domain, ∀ u v : D,
              ⟪(v : H.E), T ⟨u, hD u.property⟩⟫_ℂ =
                fixedTotalOccupationCoreElement M u v := by
  obtain ⟨R, hR, hr, hcapR, hOrd⟩ := exists_fixedTotalHigherOrdinary_bounded cap hcap
  refine ⟨R, hR, hr, hcapR, ?_⟩
  intro A hA c β hβ B hB hratio hRs P hP H D M
  let Q := trialQuarticMarkedBlock A c β
  let O := higherOrdinaryBlock A c univ
  have hP₀ : 0 ≤ P.1 := (norm_nonneg _).trans hP.le
  obtain ⟨hIO, _, K, hK, _, hKentry⟩ := hOrd A hA c hP₀ hP le_rfl univ
  obtain ⟨S, hS, hSCore, hDS, hSEntry⟩ :=
    exists_trialQuarticMarked_fixedTotal_graphCore A c β hβ hB hratio hRs hP
  have hIQ (N : ℕ) : FixedTotalCompressionIntegrable Q P hP N :=
    trialQuarticMarked_compressionIntegrable A c β hβ hB hratio hRs hP N
  have he (a b : ℕ) : M (2+a) (2+b) = (Q+O) (2+a) (2+b) :=
    trialPrescribedBlock_eq_trialQuarticMarked_add_higherOrdinary A c β _ _ (by omega) (by omega)
  have hIM (N : ℕ) : FixedTotalCompressionIntegrable M P hP N := by
    intro n hn a ha b hb u v i j
    have hh := fixedTotalCompressionIntegrable_add Q O (hIQ N) (hIO N) n hn a ha b hb u v i j
    have hf : fixedTotalEntry M a b n (fixedTotalOccupationSumWave u)
        (fixedTotalOccupationSumWave v) i j =
        fixedTotalEntry (Q+O) a b n (fixedTotalOccupationSumWave u)
          (fixedTotalOccupationSumWave v) i j := by
      funext z
      simp only [fixedTotalEntry, he a b]
    exact hf.symm ▸ hh
  refine ⟨hIM, addBoundedCollision S K, addBoundedCollision_selfAdjoint hS hK,
    addBoundedCollision_graphCore K hSCore, hDS, ?_⟩
  intro u v
  have hcore : fixedTotalOccupationCoreElement M u v = fixedTotalOccupationCoreElement (Q+O) u v :=
    fixedTotalLiftElement_congr_active M (Q+O) he P _ _ _
  rw [hcore, fixedTotalOccupationCoreElement_add_blocks Q O hIQ hIO]
  change ⟪(v : H.E), S ⟨u, hDS u.property⟩ + K u⟫_ℂ = _
  rw [inner_add_right, hSEntry, hKentry]

end QG.Scalar.Scattering
