import QG.Scalar.Scattering.Collision.Mixed.WeightedPhysicalExitHigherLogJets
import QG.Scalar.Scattering.Collision.Mixed.TrialAngularMeasuredExitDerivative

/-! Finite logarithmic jets of the exact measured trial angular operator. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private RestHilbert ExitColumn from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn
open private trialMixedRestFibreKernel from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing
open private physicalRestLogCentre exitNormedAlgebraReal exitContinuousSMulReal
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitLogDerivative
attribute [local instance] exitNormedAlgebraReal exitContinuousSMulReal
open private orderedSGLogJet measurable_orderedSGLogJet
  from QG.Scalar.Scattering.Collision.Angular.MixedAngularLogMeasured
open private mixedRestBump_bound measurable_mixedRestBumpKernel
  from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornL2
open private continuous_edgeFloor_exp
  from QG.Scalar.Scattering.Collision.Mixed.TrialAngularMeasuredExitDerivative

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by unfold angularPhase; infer_instance

/-- Angular entries of the exact log jets, including the trial profile. -/
def trialAngularHigherLogJet (A : CollisionData) (c : Constants) (β : ℝ → ℝ) (k : ℕ)
    (x : ℝ) : AngularKernel :=
  fun v u i j => orderedSGLogJet A c k x v u i j +
    iteratedDeriv k (fun y => Real.exp y * β (Real.exp y)) x • mixedRestBumpKernel A c v u i j

private theorem hasDerivAt_trialAngularHigherLogJet (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (k : ℕ)
    (hβ : ContDiff ℝ (k+1 : ℕ) (fun y => β (Real.exp y)))
    (x : ℝ) (v u : Angle) (i j : Hel) :
    HasDerivAt (fun y => trialAngularHigherLogJet A c β k y v u i j)
      (trialAngularHigherLogJet A c β (k+1) x v u i j) x := by
  have h₀ := ((contDiff_orderedSG_exp c A hCharge (k+1) v u i j).differentiable_iteratedDeriv' k x).hasDerivAt
  have h₁ := ((((Real.contDiff_exp.of_le le_top).mul hβ)).differentiable_iteratedDeriv' k x).hasDerivAt
  simpa only [trialAngularHigherLogJet, orderedSGLogJet, iteratedDeriv_succ] using
    h₀.fun_add (h₁.smul_const (mixedRestBumpKernel A c v u i j))

private theorem continuous_trialAngularHigherLogJet (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (k : ℕ)
    (hβ : ContDiff ℝ k (fun y => β (Real.exp y))) (v u : Angle) (i j : Hel) :
    Continuous (fun y => trialAngularHigherLogJet A c β k y v u i j) :=
  ((contDiff_orderedSG_exp c A hCharge k v u i j).continuous_iteratedDeriv' k).add
    ((((Real.contDiff_exp.of_le le_top).mul hβ).continuous_iteratedDeriv' k).smul continuous_const)

private theorem measurable_trialAngularHigherLogJet (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (k : ℕ) (x : ℝ) (i j : Hel) :
    Measurable (fun z : Angle × Angle => trialAngularHigherLogJet A c β k x z.1 z.2 i j) := by
  have he : Measurable (fun z : Angle × Angle => (x,z)) := measurable_const.prodMk measurable_id
  exact ((measurable_orderedSGLogJet A c hCharge k i j).comp he).add
    ((measurable_mixedRestBumpKernel A c i j).const_smul
      (iteratedDeriv k (fun y => Real.exp y * β (Real.exp y)) x))

private theorem exists_trialAngularHigherLogJet_envelope (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (k : ℕ)
    (hβ : ContDiff ℝ k (fun y => β (Real.exp y))) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ E : ℝ → ℝ, Continuous E ∧ (∀ y, 0 ≤ E y) ∧
      ∀ y, Real.exp y ≤ a → ∀ v u i j,
        ‖trialAngularHigherLogJet A c β k y v u i j‖ ≤ E y := by
  obtain ⟨a,ha,C,hC,_,_,hBare⟩ := exists_orderedSG_exp_logJet_pointwise A c hCharge k
  obtain ⟨D,hD,hBump⟩ := mixedRestBump_bound A c
  let q := iteratedDeriv k (fun y => Real.exp y * β (Real.exp y))
  let E (y : ℝ) := C * (Real.exp y * (1+|y|)^k) * (edgeFloor A (Real.exp y))⁻¹ + |q y| * D
  have hq : Continuous q := ((Real.contDiff_exp.of_le le_top).mul hβ).continuous_iteratedDeriv' k
  refine ⟨a,ha,E,?_,?_,?_⟩
  · exact (((Real.continuous_exp.mul ((continuous_const.add continuous_abs).pow k)).const_mul C).mul
      ((continuous_edgeFloor_exp A).inv₀ fun y => (edgeFloor_pos A (Real.exp y)).ne')).add
        (hq.abs.mul continuous_const)
  · intro y
    exact add_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr (edgeFloor_pos A _).le))
      (mul_nonneg (abs_nonneg _) hD)
  · intro y hy v u i j
    have hp : truncatedPole u (edgeFloor A (Real.exp y)) v ≤ (edgeFloor A (Real.exp y))⁻¹ := by
      have hη := edgeFloor_pos A (Real.exp y)
      unfold truncatedPole
      split
      · rename_i hu
        exact (inv_le_inv₀ (hη.trans_le hu) hη).mpr hu
      · exact inv_nonneg.mpr hη.le
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((hBare y hy v u i j).1).trans (mul_le_mul_of_nonneg_left hp (by positivity))
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hBump v u i j) (abs_nonneg _)

private theorem exists_trialAngularHigherLogJet_envelopes (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (m : ℕ)
    (hβ : ContDiff ℝ m (fun y => β (Real.exp y))) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∀ k ≤ m, ∃ E : ℝ → ℝ, Continuous E ∧ (∀ y, 0 ≤ E y) ∧
      ∀ y, Real.exp y ≤ a → ∀ v u i j,
        ‖trialAngularHigherLogJet A c β k y v u i j‖ ≤ E y := by
  induction m with
  | zero =>
    obtain ⟨a,ha,h⟩ := exists_trialAngularHigherLogJet_envelope A c hCharge β 0 hβ
    exact ⟨a,ha,fun k hk => by simpa [Nat.eq_zero_of_le_zero hk] using h⟩
  | succ m ih =>
    obtain ⟨a,ha,h⟩ := ih (hβ.of_le (by exact_mod_cast Nat.le_succ m))
    obtain ⟨b,hb,h'⟩ := exists_trialAngularHigherLogJet_envelope A c hCharge β (m+1) hβ
    refine ⟨min a b, ⟨lt_min ha.1 hb.1, (min_le_left _ _).trans ha.2⟩, ?_⟩
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk
    · obtain ⟨E,hEc,hEp,hE⟩ := h'
      exact ⟨E,hEc,hEp,fun y hy => hE y (hy.trans (min_le_right _ _))⟩
    · obtain ⟨E,hEc,hEp,hE⟩ := h k (Nat.lt_succ_iff.mp hk)
      exact ⟨E,hEc,hEp,fun y hy => hE y (hy.trans (min_le_left _ _))⟩

set_option maxHeartbeats 2800000 in
/-- Prescribed entry jets through order `m` lift to operator-norm jets on
the original angular column over the same small-log chart. -/
theorem exists_trialAngularOperatorLogJets (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0))
    (m : ℕ) (hβLog : ContDiff ℝ m (fun y => β (Real.exp y))) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ J : ℕ → ℝ → BoundedFibreKernel AngularIndex,
      (∀ x, J 0 x = trialMixedRestFibreKernel A c β hβ (physicalRestLogCentre c x)) ∧
      (∀ k ≤ m, ∀ x, Real.exp x < a → ∀ v u,
        (J k x).value v u = trialAngularHigherLogJet A c β k x v.1 u.1 v.2 u.2) ∧
      (∀ k < m, ∀ x, Real.exp x < a →
        HasDerivAt (fun y => (J k y).columnOperator (H := RestHilbert.E) angularPhase)
          ((J (k+1) x).columnOperator angularPhase) x) ∧
      ContDiffOn ℝ m (fun x => (J 0 x).columnOperator (H := RestHilbert.E) angularPhase)
        {x | Real.exp x < a} := by
  obtain ⟨a,ha,h⟩ := exists_trialAngularHigherLogJet_envelopes A c hCharge β m hβLog
  choose E hEc hEn hE using h
  let K (x : ℝ) := trialMixedRestFibreKernel A c β hβ (physicalRestLogCentre c x)
  let J (k : ℕ) (x : ℝ) : BoundedFibreKernel AngularIndex :=
    if k = 0 then K x
    else if hk : k ≤ m ∧ Real.exp x ≤ a then
      AngularKernel.boundedFibre (trialAngularHigherLogJet A c β k x) (E k hk.1 x)
        (hEn k hk.1 x) (measurable_trialAngularHigherLogJet A c hCharge β k x)
        (hE k hk.1 x hk.2)
    else K x
  have hZero (x : ℝ) : J 0 x = K x := by simp [J]
  have hVal (k : ℕ) (hk : k ≤ m) (x : ℝ) (hx : Real.exp x ≤ a) (v u : AngularIndex) :
      (J k x).value v u = trialAngularHigherLogJet A c β k x v.1 u.1 v.2 u.2 := by
    by_cases hk₀ : k = 0
    · subst k
      rw [hZero]
      change trialMixedRestAngularKernel A c β (physicalRestLogCentre c x) v.1 u.1 v.2 u.2 = _
      simp [physicalRestLogCentre, trialMixedRestAngularKernel_restCentre_apply,
        trialAngularHigherLogJet, orderedSGLogJet]
    · simp only [J, ite_eq_right hk₀, dite_eq_left (And.intro hk hx)]
      rfl
  let S := {x | Real.exp x < a}
  let F (k : ℕ) (x : ℝ) := (J k x).columnOperator (H := RestHilbert.E) angularPhase
  have hOpen : IsOpen S := isOpen_lt Real.continuous_exp continuous_const
  have hN (k : ℕ) (hk : k ≤ m) (x : ℝ) (hx : x ∈ S) :
      ∀ᶠ y in 𝓝 x, y ∈ S ∧ E k hk y < E k hk x + 1 :=
    (show ∀ᶠ y in 𝓝 x, y ∈ S from hOpen.mem_nhds hx).and ((hEc k hk).continuousAt.eventually
      (Iio_mem_nhds (lt_add_one (E k hk x))))
  have hCont (k : ℕ) (hk : k ≤ m) (x : ℝ) (hx : x ∈ S) : ContinuousAt (F k) x := by
    have hB : ∀ᶠ y in 𝓝 x, ∀ u v, ‖(J k y).value v u‖ ≤ E k hk x + 1 :=
      (hN k hk x hx).mono fun y hy u v => by
        rw [hVal k hk y hy.1.le]
        exact (hE k hk y hy.1.le _ _ _ _).trans hy.2.le
    apply BoundedFibreKernel.tendsto_columnOperator angularPhase (J k) (J k x) hB
    refine ae_of_all _ fun z => ?_
    rw [hVal k hk x hx.le]
    apply (continuous_trialAngularHigherLogJet A c hCharge β k
      (hβLog.of_le (by exact_mod_cast hk)) z.2.1 z.1.1 z.2.2 z.1.2).continuousAt.tendsto.congr'
    exact (show ∀ᶠ y in 𝓝 x, y ∈ S from hOpen.mem_nhds hx).mono
      fun y hy => (hVal k hk y hy.le z.2 z.1).symm
  have hD (k : ℕ) (hk : k < m) (x : ℝ) (hx : x ∈ S) :
      HasDerivAt (F k) (F (k+1) x) x := by
    have hEntry (y : ℝ) (hy : y ∈ S) (v u : AngularIndex) :
        HasDerivAt (fun t => (J k t).value v u) ((J (k+1) y).value v u) y := by
      rw [hVal (k+1) hk y hy.le]
      apply (hasDerivAt_trialAngularHigherLogJet A c hCharge β k
        (hβLog.of_le (by exact_mod_cast hk)) y v.1 u.1 v.2 u.2).congr_of_eventuallyEq
      exact (show ∀ᶠ t in 𝓝 y, t ∈ S from hOpen.mem_nhds hy).mono fun t ht => hVal k hk.le t ht.le v u
    obtain ⟨δ,hδ,hBall⟩ := Metric.mem_nhds_iff.mp (hN (k+1) hk x hx)
    have hI : Ioo (x-δ) (x+δ) ⊆ Metric.ball x δ := by
      intro y hy
      exact Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    have hX : x ∈ Ioo (x-δ) (x+δ) := ⟨by linarith, by linarith⟩
    apply BoundedFibreKernel.hasDerivAt_columnOperator_of_entry _ (J k) x (J (k+1) x)
      (C := E (k+1) hk x + 1) ?_ (ae_of_all _ fun z => hEntry x hx z.2 z.1)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hX.1 hX.2), self_mem_nhdsWithin]
      with y hy hxy u v
    have hMV := (convex_Ioo (x-δ) (x+δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => (J k t).value v u) (f' := fun t => (J (k+1) t).value v u)
      (fun t ht => (hEntry t (hBall (hI ht)).1 v u).hasDerivWithinAt)
      (fun t ht => by
        have ht' := hBall (hI ht)
        rw [hVal (k+1) hk t ht'.1.le]
        exact (hE (k+1) hk t ht'.1.le _ _ _ _).trans ht'.2.le)
      hX hy
    rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))]
    simpa only [mul_comm] using hMV
  exact ⟨a,ha,J,hZero,fun k hk x hx => hVal k hk x hx.le,hD,
    contDiffOn_of_prescribed_logJets hOpen F m
      (fun k hk x hx => (hCont k hk x hx).continuousWithinAt) hD⟩

end QG.Scalar.Scattering
