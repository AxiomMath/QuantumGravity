import QG.Scalar.Scattering.Collision.Angular.MixedAngularLogMeasured
import QG.Scalar.Scattering.Collision.Mixed.ColumnOperatorLogDerivative
import Mathlib.Analysis.Calculus.MeanValue

/-! Operator differentiation of the actual isolated angular dressing. -/

noncomputable section
open Filter MeasureTheory Set NormedSpace
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private RestHilbert ExitColumn trialMixedRestFibreKernel
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing
open private orderedSGLogJet measurable_orderedSGLogJet
  from QG.Scalar.Scattering.Collision.Angular.MixedAngularLogMeasured
open private mixedRestBump_bound measurable_mixedRestBumpKernel
  from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornL2

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by unfold angularPhase; infer_instance

private local instance : NormedSpace ℝ (ExitColumn →L[ℂ] ExitColumn) :=
  NormedSpace.restrictScalars ℝ ℂ _

private local instance : ContinuousSMul ℝ (ExitColumn →L[ℂ] ExitColumn) :=
  ⟨show Continuous (fun p : ℝ × (ExitColumn →L[ℂ] ExitColumn) => (p.1 : ℂ) • p.2) from
    (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩

private def trialAngularLogJet (A : CollisionData) (c : Constants) (β : ℝ → ℝ) (x : ℝ) :
    AngularKernel :=
  fun v u i j => orderedSGLogJet A c 1 x v u i j +
    deriv (fun y => Real.exp y * β (Real.exp y)) x • mixedRestBumpKernel A c v u i j

private theorem hasDerivAt_trialAngularEntry (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ)
    (hβ : ContDiff ℝ 1 (fun y => β (Real.exp y))) (x : ℝ) (v u : Angle) (i j : Hel) :
    HasDerivAt (fun y => trialMixedRestAngularKernel A c β
      (fixedTotalMixedRestCentre c (Real.exp y) (Real.exp_pos y)) v u i j)
      (trialAngularLogJet A c β x v u i j) x := by
  simp_rw [trialMixedRestAngularKernel_restCentre_apply A c β (Real.exp_pos _)]
  have h₀ := ((contDiff_orderedSG_exp c A hCharge 1 v u i j).differentiable (by decide) x).hasDerivAt
  have h₁ := (((Real.contDiff_exp.of_le le_top).mul hβ).differentiable (by decide) x).hasDerivAt
  simpa only [trialAngularLogJet, orderedSGLogJet, iteratedDeriv_one] using
    h₀.fun_add (h₁.smul_const (mixedRestBumpKernel A c v u i j))

set_option maxHeartbeats 1800000 in
private theorem measurable_trialAngularLogJet (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (x : ℝ) (i j : Hel) :
    Measurable (fun z : Angle × Angle => trialAngularLogJet A c β x z.1 z.2 i j) := by
  have he : Measurable (fun z : Angle × Angle => (x,z)) :=
    measurable_const.prodMk measurable_id
  let F (z : ℝ × (Angle × Angle)) := orderedSGLogJet A c 1 z.1 z.2.1 z.2.2 i j
  have hF : Measurable F := measurable_orderedSGLogJet A c hCharge 1 i j
  have h₀ : Measurable (F ∘ (fun z : Angle × Angle => (x,z))) := hF.comp he
  have h₁ : Measurable (fun z : Angle × Angle =>
      deriv (fun y => Real.exp y * β (Real.exp y)) x • mixedRestBumpKernel A c z.1 z.2 i j) :=
    (measurable_mixedRestBumpKernel A c i j).const_smul (deriv (fun y => Real.exp y * β (Real.exp y)) x)
  have h := h₀.add h₁
  change Measurable (fun z : Angle × Angle => trialAngularLogJet A c β x z.1 z.2 i j) at h
  exact h

private theorem continuous_edgeFloor_exp (A : CollisionData) :
    Continuous (fun x : ℝ => edgeFloor A (Real.exp x)) := by
  have h : Continuous (fun x : ℝ => Real.log (2 / Real.exp x)) :=
    (continuous_const.div Real.continuous_exp (fun _ => (Real.exp_pos _).ne')).log
      (fun _ => div_ne_zero (by norm_num) (Real.exp_pos _).ne')
  unfold edgeFloor
  exact continuous_const.min (continuous_const.mul
    (((h.pow 2).const_mul (-2)).add continuous_const).rexp)

set_option maxHeartbeats 2000000 in
/-- The exact trial generator on the original angular product measure
admits its signed operator derivative on the small positive log chart. -/
theorem exists_hasDerivAt_trialAngularGenerator (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ)
    (hβ : ContinuousOn β (Ioi 0)) (hβLog : ContDiff ℝ 1 (fun y => β (Real.exp y))) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∀ x, Real.exp x < a →
      ∃ J : BoundedFibreKernel AngularIndex,
        (∀ v u, J.value v u = trialAngularLogJet A c β x v.1 u.1 v.2 u.2) ∧
        HasDerivAt (fun y => Complex.I • (trialMixedRestFibreKernel A c β hβ
          (fixedTotalMixedRestCentre c (Real.exp y) (Real.exp_pos y))).columnOperator
            (H := RestHilbert.E) angularPhase)
          (Complex.I • J.columnOperator (H := RestHilbert.E) angularPhase) x := by
  obtain ⟨a,ha,C,hC,_,_,hBare⟩ := exists_orderedSG_exp_logJet_pointwise A c hCharge 1
  obtain ⟨D,hD,hBump⟩ := mixedRestBump_bound A c
  refine ⟨a,ha,?_⟩
  intro x hx
  let q (y : ℝ) := deriv (fun p => Real.exp p * β (Real.exp p)) y
  let E (y : ℝ) := C * (Real.exp y * (1+|y|)^1) * (edgeFloor A (Real.exp y))⁻¹ + |q y| * D
  have hq : Continuous q := ((Real.contDiff_exp.of_le le_top).mul hβLog).continuous_deriv_one
  have hE : Continuous E :=
    (((Real.continuous_exp.mul ((continuous_const.add continuous_abs).pow 1)).const_mul C).mul
      ((continuous_edgeFloor_exp A).inv₀ fun y => (edgeFloor_pos A (Real.exp y)).ne')).add
        (hq.abs.mul continuous_const)
  have hb (y : ℝ) (hy : Real.exp y ≤ a) (v u : Angle) (i j : Hel) :
      ‖trialAngularLogJet A c β y v u i j‖ ≤ E y := by
    have hp : truncatedPole u (edgeFloor A (Real.exp y)) v ≤ (edgeFloor A (Real.exp y))⁻¹ := by
      have hη := edgeFloor_pos A (Real.exp y)
      unfold truncatedPole
      split
      · rename_i hu
        exact (inv_le_inv₀ (hη.trans_le hu) hη).mpr hu
      · exact inv_nonneg.mpr hη.le
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((hBare y hy v u i j).1).trans
        (mul_le_mul_of_nonneg_left hp (by positivity))
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hBump v u i j) (abs_nonneg _)
  have hE₀ : 0 ≤ E x := by
    unfold E
    exact add_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr (edgeFloor_pos A _).le))
      (mul_nonneg (abs_nonneg _) hD)
  let J := AngularKernel.boundedFibre (trialAngularLogJet A c β x) (E x)
    hE₀ (measurable_trialAngularLogJet A c hCharge β x) (hb x hx.le)
  refine ⟨J, fun _ _ => rfl, ?_⟩
  let K (y : ℝ) := trialMixedRestFibreKernel A c β hβ
    (fixedTotalMixedRestCentre c (Real.exp y) (Real.exp_pos y))
  have hN₁ : ∀ᶠ y in 𝓝 x, Real.exp y < a :=
    Real.continuous_exp.continuousAt.eventually (Iio_mem_nhds hx)
  have hN₂ : ∀ᶠ y in 𝓝 x, E y < E x+1 :=
    hE.continuousAt.eventually (Iio_mem_nhds (lt_add_one (E x)))
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp ((hN₁.and hN₂) :
    {y | Real.exp y < a ∧ E y < E x+1} ∈ 𝓝 x)
  have hI : Ioo (x-δ) (x+δ) ⊆ Metric.ball x δ := by
    intro y hy
    exact Metric.mem_ball.mpr (by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hX : x ∈ Ioo (x-δ) (x+δ) := ⟨by linarith, by linarith⟩
  have hd (y : ℝ) (v u : AngularIndex) :
      HasDerivAt (fun t => (K t).value v u)
        (trialAngularLogJet A c β y v.1 u.1 v.2 u.2) y :=
    hasDerivAt_trialAngularEntry A c hCharge β hβLog y v.1 u.1 v.2 u.2
  have hs : ∀ᶠ y in 𝓝[≠] x, ∀ u v,
      ‖slope (fun t => (K t).value v u) x y‖ ≤ E x+1 := by
    have hIoo : Ioo (x-δ) (x+δ) ∈ 𝓝[≠] x :=
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hX.1 hX.2)
    filter_upwards [hIoo, self_mem_nhdsWithin] with y hy hxy u v
    have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hMV := (convex_Ioo (x-δ) (x+δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun t => (K t).value v u) (f' := fun t => trialAngularLogJet A c β t v.1 u.1 v.2 u.2)
      (fun t _ => (hd t v u).hasDerivWithinAt)
      (fun t ht => (hb t (hball (hI ht)).1.le v.1 u.1 v.2 u.2).trans (hball (hI ht)).2.le)
      hX hy
    rw [slope_def_module, norm_smul, norm_inv, inv_mul_le_iff₀ hpos]
    simpa only [mul_comm] using hMV
  have hOp := BoundedFibreKernel.hasDerivAt_columnOperator_of_entry (H := RestHilbert.E)
    angularPhase K x J hs (ae_of_all _ fun z => hd x z.2 z.1)
  exact hOp.const_smul Complex.I

end QG.Scalar.Scattering
