import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkWick
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalAddedMarkWick
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalFiniteOrdinaryLimit
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationEvolution

/-! Strong rest-carrier limits for the full physical trial prescription. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Spectral Canonical.LogMass

open private trialQuarticBlock_integrable from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCore
open private trialQuarticMarked_compressionIntegrable from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialCore
open private fixedTotalLiftElement_congr_active from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPrescription
open private norm_le_of_dense_inner from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticCoreLimit

local notation "RestCore" => fixedTotalFiniteOccupations (1,0) unitOccupationTotal_future
local notation "RestHilbert" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future

private theorem trialPrescribedCoreElement_eq_sum (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : Measurable β) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B)
    (hA : A.ratio = ratio) (hRs : A.Rs ≤ 1/2) {P : Four} (hP : P ∈ futureCone)
    (hIO : ∀ N, FixedTotalCompressionIntegrable (higherOrdinaryBlock A c univ) P hP N)
    (u v : fixedTotalFiniteOccupations P hP) :
    fixedTotalOccupationCoreElement (trialPrescribedBlock A c β) u v =
      ((fixedTotalOccupationCoreElement (trialQuarticBlock A c β) u v +
        fixedTotalOccupationCoreElement (originalMarkBlock A c) u v) +
        (fixedTotalOccupationCoreElement (addedMarkBlock A c) u v +
        fixedTotalOccupationCoreElement (higherOrdinaryBlock A c univ) u v)) := by
  obtain ⟨_, _, ho⟩ := exists_fixedTotalOriginalMark_bound A c hA
  obtain ⟨_, _, ha⟩ := exists_fixedTotalAddedMark_bound A c hRs
  have hIQ := trialQuarticBlock_integrable (hP := hP) A c β hβ hB
  have hIM₁ := fixedTotalMarked_compressionIntegrable (originalMarkBlock A c)
    (fixedTotalOriginalMark_support A c)
    (fun n u v => (ho hP n u v).1) (fun n u v => (ho hP n u v).2.1)
  have hIM₂ := fixedTotalMarked_compressionIntegrable (addedMarkBlock A c)
    (fixedTotalAddedMark_support A c)
    (fun n u v => (ha hP n u v).1) (fun n u v => (ha hP n u v).2.1)
  have hIM N := fixedTotalCompressionIntegrable_add _ _ (hIM₁ N) (hIM₂ N)
  have hI := trialQuarticMarked_compressionIntegrable A c β hβ hB hA hRs hP
  have he (a b : ℕ) : trialPrescribedBlock A c β (2+a) (2+b) =
      (trialQuarticMarkedBlock A c β + higherOrdinaryBlock A c univ) (2+a) (2+b) :=
    trialPrescribedBlock_eq_trialQuarticMarked_add_higherOrdinary A c β _ _ (by omega) (by omega)
  have hcore : fixedTotalOccupationCoreElement (trialPrescribedBlock A c β) u v =
      fixedTotalOccupationCoreElement (trialQuarticMarkedBlock A c β + higherOrdinaryBlock A c univ) u v :=
    fixedTotalLiftElement_congr_active _ _ he P _ _ _
  rw [hcore, fixedTotalOccupationCoreElement_add_blocks _ _ hI hIO, trialQuarticMarkedBlock,
    fixedTotalOccupationCoreElement_add_blocks _ _ hIQ hIM,
    fixedTotalOccupationCoreElement_add_blocks _ _ hIM₁ hIM₂]
  ring

/-- Common ordinary ceilings give convergence of the full prescribed form
against the unit ball of finite-occupation output tests. -/
theorem exists_trialPrescribed_fixedTotal_formError (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → ∀ (c : Constants) (β : ℝ → ℝ),
        Measurable β → ContinuousOn β (Ioi 0) → ∀ {B : ℝ}, (∀ t > 0, |β t| ≤ B) →
        A.ratio = ratio → A.Rs ≤ 1/2 →
        ∀ {I : Type*} {f : Filter I} [f.IsCountablyGenerated]
          {P : I → Four} {Q : Four} (hP : ∀ x, P x ∈ futureCone) (hQ : Q ∈ futureCone),
          Tendsto P f (𝓝 Q) → ∀ (u : RestCore) {η : ℝ}, 0 < η →
          ∀ᶠ x in f, ∀ v : RestCore,
            ‖fixedTotalOccupationCoreElement (trialPrescribedBlock A c β)
                (fixedTotalQuarticPhysicalCoreVector (P x) (hP x) u)
                (fixedTotalQuarticPhysicalCoreVector (P x) (hP x) v) -
              fixedTotalOccupationCoreElement (trialPrescribedBlock A c β)
                (fixedTotalQuarticPhysicalCoreVector Q hQ u)
                (fixedTotalQuarticPhysicalCoreVector Q hQ v)‖ ≤ η * ‖v.val‖ := by
  obtain ⟨R₀, _, hR₀p, hR₀c, hInt⟩ := exists_fixedTotalHigherOrdinary_bounded cap hcap
  obtain ⟨R, hRanti, hRp, hRc, hOrd⟩ := exists_fixedTotalRestOrdinary_formError R₀ hR₀p
  refine ⟨R, hRanti, hRp, fun d => (hRc d).trans (hR₀c d), ?_⟩
  intro A hA c β hβ hcβ B hB hratio hRs I f hf P Q hP hQ hPQ u η hη
  have hI {S : Four} (hS : S ∈ futureCone) :
      ∀ N, FixedTotalCompressionIntegrable (higherOrdinaryBlock A c univ) S hS N :=
    (hInt A (fun d => (hA d).trans (hRc d)) c ((norm_nonneg _).trans hS.le) hS le_rfl univ).1
  let F (M : BlockLaw) {S : Four} (hS : S ∈ futureCone) (v : RestCore) :=
    fixedTotalOccupationCoreElement M
      (fixedTotalQuarticPhysicalCoreVector S hS u) (fixedTotalQuarticPhysicalCoreVector S hS v)
  have hδ : 0 < η/4 := by positivity
  filter_upwards [eventually_fixedTotalQuarticCore_formError A c β hβ hcβ hB hP hQ hPQ u hδ,
    eventually_fixedTotalOriginalMarkCore_formError A c hratio hP hQ hPQ u hδ,
    eventually_fixedTotalAddedMarkCore_formError A c hRs hP hQ hPQ u hδ,
    hOrd A hA c hP hQ hPQ u hδ] with x hq ho ha hh
  intro v
  let D (M : BlockLaw) := F M (hP x) v - F M hQ v
  rw [trialPrescribedCoreElement_eq_sum A c β hβ hB hratio hRs (hP x) (hI (hP x)),
    trialPrescribedCoreElement_eq_sum A c β hβ hB hratio hRs hQ (hI hQ)]
  calc
    _ = ‖(D (trialQuarticBlock A c β) + D (originalMarkBlock A c)) +
        (D (addedMarkBlock A c) + D (higherOrdinaryBlock A c univ))‖ := by
      congr 1
      dsimp only [D, F]
      ring
    _ ≤ ((η/4)*‖v.val‖ + (η/4)*‖v.val‖) + ((η/4)*‖v.val‖ + (η/4)*‖v.val‖) :=
      (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (hq v) (ho v)))
        ((norm_add_le _ _).trans (add_le_add (ha v) (hh v))))
    _ = _ := by ring

/-- The graph-core realization of the full trial prescription has a
strongly continuous dependence on the future total after unit-rest transport. -/
theorem exists_trialPrescribed_fixedTotal_continuousGroup (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) → ∀ (c : Constants) (β : ℝ → ℝ),
        Measurable β → ContinuousOn β (Ioi 0) → ∀ {B : ℝ}, (∀ t > 0, |β t| ≤ B) →
        A.ratio = ratio → A.Rs ≤ 1/2 →
        ∃ (S : ∀ P : futureCone, Spectrum (fixedTotalOccupationSumHilbert P P.property))
          (G : ∀ P : futureCone, BoundedInteraction.Group (fixedTotalOccupationSumHilbert P P.property)),
          (∀ P, Stone (S P) (G P).U ∧ IsGraphCore (S P).operator (fixedTotalFiniteOccupations P P.property) ∧
            ∃ hD : fixedTotalFiniteOccupations P P.property ≤ (S P).operator.domain,
              ∀ u v : fixedTotalFiniteOccupations P P.property,
                ⟪(v.val : (fixedTotalOccupationSumHilbert P P.property).E),
                  (S P).operator ⟨u.val,hD u.property⟩⟫_ℂ =
                    fixedTotalOccupationCoreElement (trialPrescribedBlock A c β) u v) ∧
          ∀ (t : ℝ) (u : (RestHilbert).E), Continuous
            (fun P : futureCone => (fixedTotalRestGroup P P.property (G P)).U t u) := by
  obtain ⟨R₀, _, hR₀p, hR₀c, hSpectrum⟩ := exists_trialPrescribed_fixedTotal_spectrum cap hcap
  obtain ⟨R, hRanti, hRp, hRc, hForm⟩ := exists_trialPrescribed_fixedTotal_formError R₀ hR₀p
  refine ⟨R,hRanti,hRp,fun d => (hRc d).trans (hR₀c d), ?_⟩
  intro A hA c β hβ hcβ B hB hr hRs
  choose S G hS hC hD hEntry using fun P : futureCone =>
    hSpectrum A (fun d => (hA d).trans (hRc d)) c β hβ hB hr hRs P.property
  refine ⟨S,G,fun P => ⟨hS P,hC P,hD P,hEntry P⟩, ?_⟩
  intro t u
  apply continuous_iff_continuousAt.mpr
  intro Q
  apply fixedTotalRestGroup_tendsto
    (P := fun P : futureCone => P.val) (Q := Q.val)
    (fun P => P.property) Q.property hS (hS Q) (hC Q) hD (hD Q) _ t u
  intro v
  change Tendsto (fun P : futureCone =>
    fixedTotalRestQuarticCoreAction P P.property (S P).operator (hD P) v) (𝓝 Q)
    (𝓝 (fixedTotalRestQuarticCoreAction Q Q.property (S Q).operator (hD Q) v))
  have hInner (P : futureCone) (w : RestCore) :
      ⟪w.val, fixedTotalRestQuarticCoreAction P P.property (S P).operator (hD P) v⟫_ℂ =
        fixedTotalOccupationCoreElement (trialPrescribedBlock A c β)
          (fixedTotalQuarticPhysicalCoreVector P P.property v)
          (fixedTotalQuarticPhysicalCoreVector P P.property w) := by
    let e := fixedTotalOccupationSumUnitary P P.property
    change ⟪w.val, e.symm _⟫_ℂ = _
    rw [← e.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    exact hEntry P (fixedTotalQuarticPhysicalCoreVector P P.property v)
      (fixedTotalQuarticPhysicalCoreVector P P.property w)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hV : Tendsto (fun P : futureCone => P.val) (𝓝 Q) (𝓝 Q.val) := continuous_subtype_val.continuousAt
  filter_upwards [hForm A hA c β hβ hcβ hB hr hRs (fun P : futureCone => P.property)
    Q.property hV v (half_pos hε)] with P hP
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_le_of_dense_inner _ (half_pos hε).le ?_) (half_lt_self hε)
  intro w
  rw [inner_sub_right, hInner, hInner]
  exact hP w

end QG.Scalar.Scattering
