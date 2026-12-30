import QG.Scalar.Scattering.Collision.Angular.MixedAngularLogBounds
import QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeMeasurable

/-! Measured small-mass bounds for the exact isolated angular jets. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private measurable_parameter_deriv from QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeMeasurable
open private bornWeighted_memLp from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornL2

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by
  unfold angularPhase
  infer_instance

private def orderedSGLogJet (A : CollisionData) (c : Constants) (k : ℕ) (x : ℝ) : AngularKernel :=
  fun v u i j => iteratedDeriv k (fun y => orderedSG c A (Real.exp y) v u i j) x

private theorem measurable_orderedSGLogJet
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) (i j : Hel) :
    Measurable (fun z : ℝ × Angle × Angle => orderedSGLogJet A c k z.1 z.2.1 z.2.2 i j) := by
  induction k with
  | zero =>
    have he : Measurable (fun p : ℝ × Angle × Angle => (Real.exp p.1, p.2)) :=
      (Real.measurable_exp.comp measurable_fst).prodMk measurable_snd
    simpa only [orderedSGLogJet, iteratedDeriv_zero, Function.comp_def] using
      (measurable_orderedSG c A i j).comp he
  | succ k ih =>
    simp only [orderedSGLogJet, iteratedDeriv_succ]
    exact measurable_parameter_deriv
      (fun x (z : Angle × Angle) => orderedSGLogJet A c k x z.1 z.2 i j)
      ih (fun z => (contDiff_orderedSG_exp c A hCharge (k+1) z.1 z.2 i j).differentiable_iteratedDeriv' k)

private theorem exists_orderedSGLogJet_control
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ S ≥ (0 : ℝ), ∃ W ≥ (0 : ℝ), ∀ x,
      Real.exp x ≤ a → ∃ R,
      let t := Real.exp x
      let B := t * (1+|x|)^k
      AngularEntryControl (orderedSGLogJet A c k x) R (S * B * (1+(Real.log (2/t))^2)) (W*B) := by
  obtain ⟨a,ha,C,hC,W,hW,h⟩ := exists_orderedSG_exp_logJet_pointwise A c hCharge k
  let L := |Real.log fractionPower + chiConstant A.χ|
  let K := 1 + 288 * (2+L)
  let M := phaseTwo.real univ
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨a,ha,C*M*K,by positivity,W,hW,fun x hx => ?_⟩
  let t := Real.exp x
  let η := edgeFloor A t
  let B := t * (1+|x|)^k
  have hB : 0 ≤ B := by unfold B t; positivity
  have hη : 0 < η := edgeFloor_pos A t
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hlog : 1 + 288 * Real.log η⁻¹ ≤ K * (1 + (Real.log (2/t))^2) := by
    have hL : 0 ≤ L := abs_nonneg _
    have he := edgeFloor_log_le A t
    change Real.log η⁻¹ ≤ 2 * Real.log (2/t)^2 + L at he
    dsimp only [K]
    nlinarith [mul_nonneg hL (sq_nonneg (Real.log (2/t)))]
  let F := orderedSGLogJet A c k x
  have hm (i j : Hel) : Measurable (fun z : Angle × Angle => F z.1 z.2 i j) := by
    have he : Measurable (fun z : Angle × Angle => (x,z)) :=
      measurable_const.prodMk measurable_id
    simpa only [Function.comp_def] using (measurable_orderedSGLogJet A c hCharge k i j).comp he
  have hcap (v u : Angle) (i j : Hel) :
      ‖F v u i j‖ ≤ C * B * truncatedPole u η v := (h x hx v u i j).1
  have hR (v u : Angle) (i j : Hel) : ‖F v u i j‖ ≤ C * B * η⁻¹ := by
    apply (hcap v u i j).trans (mul_le_mul_of_nonneg_left _ (mul_nonneg hC hB))
    unfold truncatedPole
    split
    · rename_i hu
      exact (inv_le_inv₀ (hη.trans_le hu) hη).mpr hu
    · exact inv_nonneg.mpr hη.le
  have hmaj (u : Angle) : (∫ v, (C*B)*truncatedPole u η v ∂phaseTwo) ≤
      (C*M*K) * B * (1+(Real.log (2/t))^2) := by
    rw [integral_const_mul]
    calc
      _ ≤ (C*B) * (M * (1+288*Real.log η⁻¹)) :=
        mul_le_mul_of_nonneg_left (integral_truncatedPole_le u hη hη₁) (mul_nonneg hC hB)
      _ ≤ (C*B) * (M * (K * (1+(Real.log (2/t))^2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hM) (mul_nonneg hC hB)
      _ = _ := by ring
  change ∃ R : ℝ, AngularEntryControl F R ((C*M*K) * B * (1+(Real.log (2/t))^2)) (W*B)
  refine ⟨C*B*η⁻¹, ⟨hm,hR,?_,?_,?_⟩⟩
  · intro v i j
    refine (integral_mono (integrable_angularSlice_norm hm hR (measurable_const.prodMk measurable_id) i j)
      ((integrable_truncatedPole v hη).const_mul (C*B)) (fun u => ?_)).trans (hmaj v)
    simpa only [id_eq, truncatedPole, pairFraction_comm u v] using hcap v u i j
  · intro u i j
    exact (integral_mono (integrable_angularSlice_norm hm hR (measurable_id.prodMk measurable_const) i j)
      ((integrable_truncatedPole u hη).const_mul (C*B)) (fun v => hcap v u i j)).trans (hmaj u)
  · exact fun v u i j => (h x hx v u i j).2

/-- In the original rest angular measures the exact isolated logarithmic
jets satisfy both Schur bounds and the deflection-weighted L² estimate.
The mass scale and constants are uniform in the directions and spin labels. -/
theorem exists_orderedSG_exp_logJet_measured
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ S ≥ (0 : ℝ), ∃ W ≥ (0 : ℝ), ∀ x,
      Real.exp x ≤ a →
      let t := Real.exp x
      let B := t * (1+|x|)^k
      let J := fun v u i j => iteratedDeriv k (fun y => orderedSG c A (Real.exp y) v u i j) x
      let V := fun z : AngularIndex × AngularIndex =>
        physicalMixedDeflectionWeight z * (Complex.I * J z.1.1 z.2.1 z.1.2 z.2.2)
      (∃ R, AngularEntryControl J R (S * B * (1+(Real.log (2/t))^2)) (W*B)) ∧
      ∃ hV : MemLp V 2 (angularPhase.prod angularPhase),
        ‖hV.toLp V‖ ≤ mixedAngularNormFactor * (W * B) := by
  obtain ⟨a,ha,S,hS,W,hW,h⟩ := exists_orderedSGLogJet_control A c hCharge k
  refine ⟨a,ha,S,hS,W,hW,fun x hx => ?_⟩
  obtain ⟨R,hc⟩ := h x hx
  let B := Real.exp x * (1+|x|)^k
  let J := orderedSGLogJet A c k x
  let V := fun z : AngularIndex × AngularIndex =>
    physicalMixedDeflectionWeight z * (Complex.I * J z.1.1 z.2.1 z.1.2 z.2.2)
  have hV : MemLp V 2 (angularPhase.prod angularPhase) := bornWeighted_memLp J hc.meas hc.weight
  refine ⟨⟨R,hc⟩,hV,?_⟩
  change ‖hV.toLp V‖ ≤ mixedAngularNormFactor * (W * B)
  unfold mixedAngularNormFactor
  apply Lp.norm_le_of_ae_bound (by unfold B; positivity : 0 ≤ W * B)
  filter_upwards [hV.coeFn_toLp] with z hz
  rw [hz]
  change ‖physicalMixedDeflectionWeight z * (Complex.I * J z.1.1 z.2.1 z.1.2 z.2.2)‖ ≤ W * B
  rw [physicalMixedDeflectionWeight, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (angularWeight_bounds z.1.1 z.2.1).1, norm_mul, Complex.norm_I, one_mul]
  exact hc.weight _ _ _ _

end QG.Scalar.Scattering
