import QG.Scalar.Scattering.Collision.Mixed.MixedLogPicard
import QG.Scalar.Scattering.Collision.Mixed.MixedCollisionChoice
import QG.Scalar.Scattering.Collision.Generators.FullSignedComparison
import QG.Scalar.Scattering.Collision.Angular.SubleadingMiddle
import QG.Scalar.Scattering.Collision.Angular.SubleadingHigherRows

/-! Choose the physical cutoffs, charge, groups and smooth adjustment once.
The mass chart precedes the final widths. Its estimates apply at the
edge itself, where the supported solution joins the zero profile. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical

open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private ordinaryMixedRestColumnLp_zero from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionSupport

/-- Data retained for the global packet comparison. In particular every
fixed-total group belongs to the same solution as the installed profile. -/
structure SmoothMixedCollision (c : Constants) (A : CollisionData) (T : ℝ) where
  solution : MixedCollisionSolution c A T
  ratio_eq : A.ratio = ratio
  adjustment : Adjustment
  profile : adjustment.β = mixedAdjustmentProfile solution.contraction.fixedPoint
  support : ∀ t ≥ T, adjustment.β t = 0
  jets : ∀ j, ∃ C ≥ (0 : ℝ), ∀ x,
    ‖iteratedDeriv j (mixedAdjustmentLogProfile solution.contraction.fixedPoint) x‖ ≤ C
  ordinary : ∀ d, A.R d ≤ 1/2
  mark : A.Rs ≤ 1/2
  column : Continuous (fixedTotalPhysicalMixedColumnLp A c)
  integrable : ∀ P : futureCone, ∀ n,
    FixedTotalCompressionIntegrable (higherOrdinaryBlock A c univ) P P.property n
  summable : ∀ P : futureCone,
    Summable (fun n => ‖fixedTotalPhysicalOrdinaryColumnTerm A c P n‖)
  middle : solution.SubleadingMiddle
  higher : SubleadingHigherRows c A

private theorem continuous_column_of_ceiling (A : CollisionData) (c : Constants)
    (hR : ∀ d, A.R d ≤ 1/2) (hRs : A.Rs ≤ 1/2)
    (h : ∀ P : futureCone, c.vertex * invariantMass P < 1 →
      ContinuousAt (fixedTotalPhysicalMixedColumnLp A c) P) :
    Continuous (fixedTotalPhysicalMixedColumnLp A c) := by
  have hz : Continuous (fun Q : futureCone => c.vertex * invariantMass Q) := by
    unfold invariantMass minkowski
    fun_prop
  refine continuous_iff_continuousAt.mpr fun P => ?_
  rcases lt_or_ge (c.vertex * invariantMass P) 1 with hp|hp
  · exact h P hp
  · have hp' : 1/2 < c.vertex * invariantMass P := by linarith
    have hzero : fixedTotalPhysicalMixedColumnLp A c =ᶠ[𝓝 P] fun _ => 0 := by
      filter_upwards [hz.continuousAt.eventually (Ioi_mem_nhds hp')] with Q hQ
      exact fixedTotalPhysicalMixedColumnLp_zero_above A c Q
        (fun d _ => (hR d).trans hQ.le) (hRs.trans hQ.le)
    exact continuousAt_const.congr_of_eventuallyEq hzero

/-- For arbitrary positive degree budgets and upper bounds on the mass
threshold and exit radii, construct the exact smooth fixed point. -/
theorem exists_smoothMixedCollision (c : Constants) (T₀ L : ℝ) (hT₀ : T₀ ∈ Ioo (0 : ℝ) 1)
    (hL : 0 < L) (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (μ contact g : ℝ) (hμ : 0 < μ) (hg : 0 < g) :
    ∃ A : CollisionData, A.χ = step ∧ A.μ = μ ∧ A.contact = contact ∧ A.fixedPoint = g ∧
      A.bump = ⇑bump ∧ A.adjust = 0 ∧ A.ratio = ratio ∧
      (∀ n, A.R n < budget n) ∧ max (A.R 5) A.Rs < L ∧
      ∃ T < T₀, Nonempty (SmoothMixedCollision c A T) := by
  obtain ⟨R,_,hR,hRc,hCol⟩ := exists_fixedTotalPhysicalMixedColumnLp
    (fun n => min (budget n) (1/2)) (fun n => lt_min (hb n) (by norm_num))
  obtain ⟨Q,_,hQ,hQc,hInt⟩ := exists_fixedTotalHigherOrdinary_bounded R hR
  obtain ⟨R₁,h₁,h₁Q,hmiddle⟩ := exists_subleadingMiddle Q hQ
  obtain ⟨R₂,h₂,h₂₁,hhigher⟩ := exists_subleadingHigherRows R₁ h₁
  let P (A : CollisionData) (T : ℝ) :=
    ∃ a > T, ∃ F : MixedLogWickFamily A c, MixedLogChart A c {y | Real.exp y < a} F
  obtain ⟨A,hχ,hμA,hcontact,hgA,hbump,hzero,hratio,hbudget,hcap,T,hT,S,hS,a,ha,F,H⟩ :=
    exists_mixedCollisionSolution_with c T₀ L hT₀ hL R₂ h₂ μ contact g hμ hg P
      (fun base _ hratio hcharge => by
        obtain ⟨Q,hQ,a,ha,h⟩ := exists_mixedLogChart base c hratio hcharge
        exact ⟨Q,hQ,a,ha.1,fun _ ht widths h₁ h₂ => ⟨a,ht.2,h widths h₁ h₂⟩⟩)
  have hs : IsOpen {y | Real.exp y < a} := isOpen_lt Real.continuous_exp continuous_const
  obtain ⟨hsmooth,hjets⟩ := H.smooth_fixedPoint hs S.toRealizedMixedPicard S.range
    (fun _ hx => hx.trans_lt ha) hS
  obtain ⟨α,hα,hzeroα,_⟩ := S.install hsmooth
  obtain ⟨_,_,_,hCol⟩ := hCol c
  have hA₁ (d : ℕ) := (hbudget d).trans_le (h₂₁ d)
  have hA (d : ℕ) := (hA₁ d).trans_le (h₁Q d)
  have hR' (d : ℕ) := (hA d).trans_le (hQc d)
  have hc := hCol A (fun d => (hR' d).le) H.mark
  have hr (d : ℕ) := (hR' d).trans_le (hRc d)
  refine ⟨A,hχ,hμA,hcontact,hgA,hbump,hzero,hratio,
    fun d => (hr d).trans_le (min_le_left _ _),hcap,T,hT,
    ⟨⟨S,hratio,α,hα,hzeroα,hjets,fun d => (hr d).le.trans (min_le_right _ _),H.mark,?_,?_,?_,
      hmiddle c A T (fun d => (hA₁ d).le) hratio H.mark S,
      hhigher c A (fun d => (hbudget d).le) hratio H.mark⟩⟩⟩
  · exact continuous_column_of_ceiling A c
      (fun d => (hr d).le.trans (min_le_right _ _)) H.mark (fun P hp => (hc P hp).2.1)
  · intro P
    exact (hInt A (fun d => (hA d).le) c
      ((norm_nonneg P.val.2).trans P.property.le) P.property le_rfl univ).1
  · intro P
    rcases lt_or_ge (c.vertex * invariantMass P) 1 with hp|hp
    · exact (hc P hp).1
    have hz (n : ℕ) : fixedTotalPhysicalOrdinaryColumnTerm A c P n = 0 := by
      unfold fixedTotalPhysicalOrdinaryColumnTerm
      have he : ordinaryMixedRestColumnLp A c n P = 0 := by
        apply ordinaryMixedRestColumnLp_zero
        intro u v
        by_cases hd : 5 ≤ 2+(2+n)
        · have hceil : A.R (2+(2+n)) ≤ c.vertex * invariantMass P :=
            (hr _).le.trans ((min_le_right _ _).trans (by linarith))
          exact ordinaryMixedRestEntry_eq_zero_above A c n P.property hceil u v
        · simp [ordinaryMixedRestEntry, higherOrdinaryBlock, hd]
      rw [he]
      exact (((fixedTotalRestColumnInclusion n).comp (mixedRestSpinAction n P)).compLpₗ
        2 angularPhase).map_zero
    simp only [hz,norm_zero,summable_zero]

namespace SmoothMixedCollision
variable {c : Constants} {A : CollisionData} {T : ℝ} (D : SmoothMixedCollision c A T)

/-- The actual collision prescription used by both the Fock lift and
the finite occupation entries of the solution's Stone groups. -/
theorem prescription :
    prescribedBlock (adjusted A D.adjustment) c true =
      trialPrescribedBlock A c (mixedAdjustmentProfile D.solution.contraction.fixedPoint) := by
  rw [← D.profile]
  exact (trialPrescribedBlock_adjusted A c D.adjustment).symm

theorem fixed_deflection (t : PositiveMassParameter) :
    fixedTotalMixedDeflection A c D.adjustment.β (D.adjustment.smooth 0).continuousOn
      (physicalRestCentre c t) (D.solution.restGroups D.solution.contraction.fixedPoint t) =
        deflection (orderedExponential c (adjusted A D.adjustment) t) t := by
  rw [orderedExponential_adjusted_eq]
  have he := D.solution.toRealizedMixedPicard.solves t
  have hc : ∀ β : ℝ → ℝ, ∀ hβ : ContinuousOn β (Ioi 0),
      β = mixedAdjustmentProfile D.solution.contraction.fixedPoint →
      fixedTotalMixedDeflection A c β hβ (physicalRestCentre c t)
        (D.solution.restGroups D.solution.contraction.fixedPoint t) =
          deflection (orderedExponential c A t) t := by
    rintro β hβ rfl
    exact he
  exact hc _ _ D.profile

/-- Every realization receives the signed generator with the same windows,
calibrated charge, ordinary reserves and lower rows. -/
theorem installation {x : Realized c} (p : Packets x) :
    let B := adjusted A D.adjustment
    WindowSeparation B c ∧ OrderedChargeEquation c B ∧
    Ceilings p B ∧ OrdinaryBandReserve p B ∧ LowerOrdinaryRows p B ∧
    ∃ h : FullCollisionCoreBounds p B,
      IdentityInjections h.fullSignedRealization ∧ GeneratorLaw h.fullSignedPackets B true := by
  obtain ⟨hw,hq,hp⟩ := D.solution.preparation D.adjustment
  obtain ⟨hc,h,hr,hl⟩ := hp p
  exact ⟨hw,hq,hc,hr,hl,h,h.fullSignedRealization_identity,h.fullSignedRealization_generator⟩

end SmoothMixedCollision

end QG.Scalar.Scattering
