import QG.Scalar.Scattering.Collision.Angular.SubleadingExitKernel
import QG.Scalar.Scattering.Collision.Angular.AngularTree
import QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-! The physical two-particle column of the scalar incident exit. -/

noncomputable section

open Filter Function MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private subleadingPair_measurePreserving subleadingPair_ae_iff subleadingScalarSpin
  from QG.Scalar.Scattering.Collision.Angular.SubleadingRest
open private subleadingEven_integrable from QG.Scalar.Scattering.Collision.Angular.SubleadingGeneratorElastic
open private injectionAntipode subleadingEven_measurable from QG.Scalar.Scattering.Collision.Angular.SubleadingInjection
open private exitSwap tensorPair subleadingExitKernel_tree subleadingExitKernel_screen
  subleadingExitKernel_swap opposite_antipode from QG.Scalar.Scattering.Collision.Angular.SubleadingExitKernel
open private measurable_mixed_angleOf from QG.Scalar.Scattering.Collision.Mixed.MixedTestValidity
open private spinScreened_integral from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct
open private measurableSet_spinScreened from QG.Scalar.Scattering.Radial.OccupationRadialValid
open private occupationFibreMeasure_finite from QG.Scalar.Scattering.Collision.Occupation.FixedTotalSpectatorMeasure

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

private theorem subleadingExitKernel_bound (A : CollisionData) (c : Constants) {ξ : ℝ}
    (hξ : 0 < ξ) :
    ∃ C ≥ (0 : ℝ), ∀ (l a : Angle) (j : Spins 2),
      ‖subleadingExitKernel A c (c.mass * Real.sqrt ξ) l a j‖ ≤ C := by
  obtain ⟨B,hB,hweight⟩ := ordered_weight_away_zero A ξ hξ
  obtain ⟨D,hD,htree⟩ := pair_tree_uniform c
  let m := c.mass * Real.sqrt ξ
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr hξ)
  refine ⟨B / ξ / 2 * (m^2 * D), by positivity, fun l a j => ?_⟩
  rw [subleadingExitKernel_tree A c hξ l a j]
  by_cases hj : tensorPair j
  · let d := pairFraction a l
    let T := ‖treeEntry c (opposite m a.val) (opposite m l.val) subleadingScalarSpin j‖
    have hw : |pairChargeMultiplier A ξ ⟪a.val,l.val⟫_ℝ| ≤ (B / ξ) * d :=
      hweight ξ le_rfl _ (angle_fraction a l).1
    have ht : d * T ≤ m^2 * D := htree m hm a l subleadingScalarSpin j
    simp only [ite_eq_left hj, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    change |pairChargeMultiplier A ξ ⟪a.val,l.val⟫_ℝ| / 2 * T ≤ _
    calc
      _ ≤ ((B / ξ) * d / 2) * T := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hw (by norm_num)) (norm_nonneg _)
      _ = (B / ξ / 2) * (d * T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  · simp only [ite_eq_right hj, norm_zero]
    positivity

private theorem subleadingExitIntegrand_measurable
    (A : CollisionData) (c : Constants) (m : ℝ) (u : Lp ℂ 2 phaseTwo) (j : Spins 2) :
    Measurable (fun z : Angle × Angle => subleadingExitKernel A c m z.2 z.1 j * subleadingEven u z.1) :=
  (measurable_subleadingExitKernel A c m j).mul ((subleadingEven_measurable u).comp measurable_fst)

private theorem subleadingExitIntegrand_integrable (A : CollisionData) (c : Constants)
    {ξ : ℝ} (hξ : 0 < ξ) (u : Lp ℂ 2 phaseTwo) (l : Angle) (j : Spins 2) :
    Integrable (fun a => subleadingExitKernel A c (c.mass * Real.sqrt ξ) l a j * subleadingEven u a)
      phaseTwo := by
  obtain ⟨C,hC,hbound⟩ := subleadingExitKernel_bound A c hξ
  have h := (subleadingExitIntegrand_measurable A c (c.mass * Real.sqrt ξ) u j).comp
    (measurable_id.prodMk (measurable_const (a := l)))
  refine ((subleadingEven_integrable u).norm.const_mul C).mono' h.aestronglyMeasurable ?_
  exact Eventually.of_forall fun a => (norm_mul _ _).trans_le
    (mul_le_mul_of_nonneg_right (hbound l a j) (norm_nonneg _))

/-- Convolution of the scalar incident wave with the physical two-tensor row. -/
def subleadingExitAngular (A : CollisionData) (c : Constants) (m : ℝ)
    (u : Lp ℂ 2 phaseTwo) (l : Angle) (j : Spins 2) : ℂ :=
  ∫ a, subleadingExitKernel A c m l a j * subleadingEven u a ∂phaseTwo

private theorem measurable_subleadingExitAngular (A : CollisionData) (c : Constants) (m : ℝ)
    (u : Lp ℂ 2 phaseTwo) (j : Spins 2) :
    Measurable (fun l => subleadingExitAngular A c m u l j) :=
  (subleadingExitIntegrand_measurable A c m u j).stronglyMeasurable.integral_prod_left'.measurable

private theorem subleadingExitAngular_bound (A : CollisionData) (c : Constants)
    {ξ : ℝ} (hξ : 0 < ξ) (u : Lp ℂ 2 phaseTwo) :
    ∃ C ≥ (0 : ℝ), ∀ (l : Angle) (j : Spins 2),
      ‖subleadingExitAngular A c (c.mass * Real.sqrt ξ) u l j‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := subleadingExitKernel_bound A c hξ
  refine ⟨C * (∫ a, ‖subleadingEven u a‖ ∂phaseTwo), mul_nonneg hC (integral_nonneg (fun _ => norm_nonneg _)),
    fun l j => ?_⟩
  unfold subleadingExitAngular
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  exact integral_mono (subleadingExitIntegrand_integrable A c hξ u l j).norm
    ((subleadingEven_integrable u).norm.const_mul C) (fun a => (norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_right (hbound l a j) (norm_nonneg _)))

private theorem subleadingExitAngular_screen (A : CollisionData) (c : Constants) {ξ : ℝ}
    (hξ : 0 < ξ) (u : Lp ℂ 2 phaseTwo) (l : Angle) :
    let m := c.mass * Real.sqrt ξ
    SpinScreened (opposite m l.val) (subleadingExitAngular A c m u l) := by
  intro m
  let f (a : Angle) (j : Spins 2) := subleadingExitKernel A c m l a j * subleadingEven u a
  have hs : ∀ᵐ a ∂phaseTwo, SpinScreened (opposite m l.val) (f a) :=
    Eventually.of_forall fun a => by
      have he : f a = fun j => subleadingEven u a * subleadingExitKernel A c m l a j :=
        funext fun j => mul_comm _ _
      rw [he]
      exact spinScreened_const_mul (subleadingEven u a) (subleadingExitKernel_screen A c hξ l a)
  change SpinScreened (opposite m l.val) (fun j => ∫ a, f a j ∂phaseTwo)
  exact spinScreened_integral hs (subleadingExitIntegrand_integrable A c hξ u l)

private theorem subleadingExitAngular_swap (A : CollisionData) (c : Constants) {ξ : ℝ}
    (hξ : 0 < ξ) (u : Lp ℂ 2 phaseTwo) (l : Angle) (j : Spins 2) :
    let m := c.mass * Real.sqrt ξ
    subleadingExitAngular A c m u (injectionAntipode l) (j ∘ exitSwap) =
      subleadingExitAngular A c m u l j := by
  intro m
  unfold subleadingExitAngular
  exact integral_congr_ae (Eventually.of_forall fun a =>
    congrArg (fun w => w * subleadingEven u a) (subleadingExitKernel_swap A c hξ l a j))

private theorem restPair_perm (σ : Equiv.Perm (Fin 2)) :
    σ = Equiv.refl _ ∨ σ = exitSwap := by
  have h (t : Fin 2) : t = 0 ∨ t = 1 := by fin_cases t <;> decide
  rcases h (σ 0) with h₀ | h₀
  · have h₁ : σ 1 = 1 := (h (σ 1)).resolve_left
      (fun h => (by decide : (1 : Fin 2) ≠ 0) (σ.injective (h.trans h₀.symm)))
    left
    apply Equiv.ext
    intro t
    fin_cases t
    · exact h₀
    · exact h₁
  · have h₁ : σ 1 = 0 := (h (σ 1)).resolve_right
      (fun h => (by decide : (1 : Fin 2) ≠ 0) (σ.injective (h.trans h₀.symm)))
    right
    apply Equiv.ext
    intro t
    fin_cases t
    · change σ 0 = 1
      exact h₀
    · change σ 1 = 0
      exact h₁

private theorem exitRestPair (c : Constants) {ξ : ℝ} (hξ : 0 < ξ) (l : Angle) :
    boostedRestPair (physicalRestCentre c ⟨ξ,hξ⟩) l = opposite (c.mass * Real.sqrt ξ) l.val :=
  boostedRestPair_at_rest (mul_pos (planck_pos c) (Real.sqrt_pos.mpr hξ)) l

private theorem exitRestAngle (c : Constants) {ξ : ℝ} (hξ : 0 < ξ) (l : Angle) :
    angleOf (boostedRestPair (physicalRestCentre c ⟨ξ,hξ⟩) l 0) = l := by
  rw [exitRestPair c hξ l]
  exact angleOf_smul_angle _ (half_pos (mul_pos (planck_pos c) (Real.sqrt_pos.mpr hξ))) _

private def subleadingExitShell (A : CollisionData) (c : Constants) (m : ℝ)
    (u : Lp ℂ 2 phaseTwo) (q : Shell 2) : FixedTotalSpin 0 :=
  WithLp.toLp 2 (subleadingExitAngular A c m u (angleOf (q 0)))

private theorem subleadingExitShell_chart (A : CollisionData) (c : Constants) {ξ : ℝ}
    (hξ : 0 < ξ) (u : Lp ℂ 2 phaseTwo) (l : Angle) :
    (subleadingExitShell A c (c.mass * Real.sqrt ξ) u (boostedRestPair (physicalRestCentre c ⟨ξ,hξ⟩) l)).ofLp =
      subleadingExitAngular A c (c.mass * Real.sqrt ξ) u l := by
  unfold subleadingExitShell
  rw [exitRestAngle c hξ]

private theorem measurable_subleadingExitShell_apply (A : CollisionData) (c : Constants) (m : ℝ)
    (u : Lp ℂ 2 phaseTwo) (j : Spins 2) :
    Measurable (fun q => (subleadingExitShell A c m u q).ofLp j) :=
  (measurable_subleadingExitAngular A c m u j).comp (measurable_mixed_angleOf.comp (measurable_pi_apply 0))

private theorem subleadingExitShell_memLp (A : CollisionData) (c : Constants)
    {ξ : ℝ} (hξ : 0 < ξ) (u : Lp ℂ 2 phaseTwo) :
    MemLp (subleadingExitShell A c (c.mass * Real.sqrt ξ) u) 2
      (occupationFibreMeasure 0 (physicalRestCentre c ⟨ξ,hξ⟩)) := by
  let P := physicalRestCentre c ⟨ξ,hξ⟩
  let m := c.mass * Real.sqrt ξ
  let : IsFiniteMeasure (occupationFibreMeasure 0 P) := occupationFibreMeasure_finite 0 P
  obtain ⟨C,_,hC⟩ := subleadingExitAngular_bound A c hξ u
  apply MemLp.of_eval_piLp
  intro j
  exact (memLp_top_of_bound (measurable_subleadingExitShell_apply A c m u j).aestronglyMeasurable C
    (Eventually.of_forall fun q => hC (angleOf (q 0)) j)).mono_exponent (by simp)

private def subleadingExitSlot (A : CollisionData) (c : Constants) {ξ : ℝ}
    (hξ : 0 < ξ) (u : Lp ℂ 2 phaseTwo) :
    fixedTotalOccupation 0 (physicalRestCentre c ⟨ξ,hξ⟩) (physicalRestCentre c ⟨ξ,hξ⟩).property := by
  let P := physicalRestCentre c ⟨ξ,hξ⟩
  let m := c.mass * Real.sqrt ξ
  let F := subleadingExitShell A c m u
  let hLp := subleadingExitShell_memLp A c hξ u
  refine ⟨hLp.toLp F, ?_, ?_⟩
  · have hs : ∀ᵐ q ∂occupationFibreMeasure 0 P, SpinScreened q (F q).ofLp :=
      (subleadingPair_ae_iff P P.property
        (measurableSet_spinScreened measurable_id (measurable_subleadingExitShell_apply A c m u))).mpr
        (Eventually.of_forall fun l => by
          rw [subleadingExitShell_chart A c hξ u l, exitRestPair c hξ l]
          exact subleadingExitAngular_screen A c hξ u l)
    filter_upwards [hLp.coeFn_toLp, hs] with q hq hsq
    rw [hq]
    exact hsq
  · intro σ
    have hsym : ∀ᵐ q ∂occupationFibreMeasure 0 P, ∀ j : Spins 2,
        (F (q ∘ σ)).ofLp (j ∘ σ) = (F q).ofLp j := by
      have hMeas : MeasurableSet {q | ∀ j : Spins 2, (F (q ∘ σ)).ofLp (j ∘ σ) = (F q).ofLp j} := by
        simp only [ofPred_forall]
        apply MeasurableSet.iInter
        intro j
        exact measurableSet_eq_fun
          ((measurable_subleadingExitShell_apply A c m u (j ∘ σ)).comp
            (occupationFibreMeasure_perm_preserving 0 P.property σ).measurable)
          (measurable_subleadingExitShell_apply A c m u j)
      apply (subleadingPair_ae_iff P P.property hMeas).mpr
      exact Eventually.of_forall fun l j => by
          rcases restPair_perm σ with rfl | rfl
          · rfl
          · have hswap : boostedRestPair P l ∘ exitSwap = boostedRestPair P (injectionAntipode l) := by
              rw [exitRestPair c hξ l, exitRestPair c hξ (injectionAntipode l), opposite_antipode]
            change (F (boostedRestPair P l ∘ exitSwap)).ofLp (j ∘ exitSwap) = (F (boostedRestPair P l)).ofLp j
            rw [hswap, subleadingExitShell_chart A c hξ u, subleadingExitShell_chart A c hξ u]
            exact subleadingExitAngular_swap A c hξ u l j
    filter_upwards [hLp.coeFn_toLp, (occupationFibreMeasure_perm_preserving 0 P.property σ).quasiMeasurePreserving.ae
      hLp.coeFn_toLp, hsym] with q hq hq' hsymq
    intro j
    rw [hq, hq']
    exact hsymq j

private theorem ae_subleadingExitSlot (A : CollisionData) (c : Constants) {ξ : ℝ}
    (hξ : 0 < ξ) (u : Lp ℂ 2 phaseTwo) :
    let P := physicalRestCentre c ⟨ξ,hξ⟩
    let m := c.mass * Real.sqrt ξ
    ∀ᵐ l ∂phaseTwo, fixedTotalOccupationWave (subleadingExitSlot A c hξ u) (boostedRestPair P l) =
      subleadingExitAngular A c m u l := by
  intro P m
  have h := (subleadingPair_measurePreserving P P.property).quasiMeasurePreserving
  filter_upwards [h.ae (fixedTotalOccupationWave_ae (subleadingExitSlot A c hξ u)),
    h.ae (subleadingExitShell_memLp A c hξ u).coeFn_toLp] with l hl hl'
  exact hl.trans ((congrArg WithLp.ofLp hl').trans (subleadingExitShell_chart A c hξ u l))

end QG.Scalar.Scattering
