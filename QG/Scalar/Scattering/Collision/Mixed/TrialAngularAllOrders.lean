import QG.Scalar.Scattering.Collision.Mixed.TrialAngularLogJetBounds

/-! Angular logarithmic jets on a fixed geometric mass chart. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private RestHilbert ExitColumn from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn
open private trialMixedRestFibreKernel from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedRestDressing
open private physicalRestLogCentre exitNormedAlgebraReal exitContinuousSMulReal
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitLogDerivative
attribute [local instance] exitNormedAlgebraReal exitContinuousSMulReal
open private orderedSGLogJet measurable_orderedSGLogJet
  from QG.Scalar.Scattering.Collision.Angular.MixedAngularLogMeasured
open private mixedRestBump_bound mixedRestBorn_bound from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornL2
open private continuous_edgeFloor_exp
  from QG.Scalar.Scattering.Collision.Mixed.TrialAngularMeasuredExitDerivative
open private smallAngularMultiplier exists_iteratedDeriv_exp_smallAngularMultiplier_le
  iteratedDeriv_orderedSG_exp_small smallAngularMultiplier_zero_local
  from QG.Scalar.Scattering.Collision.Angular.MixedAngularLogBounds
open private measurable_trialAngularHigherLogJet continuous_trialAngularHigherLogJet
  hasDerivAt_trialAngularHigherLogJet from QG.Scalar.Scattering.Collision.Mixed.TrialAngularHigherLogJets
open private angularPhase_integral_le from QG.Scalar.Scattering.Collision.Angular.AngularSchur
open private trialAngularLogJet_integral_le tendsto_trialAngularLogJet_price angularLogJet_price_le
  from QG.Scalar.Scattering.Collision.Mixed.TrialAngularLogJetBounds

private local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private local instance : IsFiniteMeasure angularPhase := by unfold angularPhase; infer_instance

private def angularAllOrdersCap (A : CollisionData) : ℝ := min 1 (A.edge/4)

private theorem angularAllOrdersCap_mem (A : CollisionData) :
    angularAllOrdersCap A ∈ Ioc (0 : ℝ) 1 :=
  ⟨lt_min one_pos (div_pos A.small.2.1 (by norm_num)), min_le_left _ _⟩

private theorem exists_orderedSG_exp_logJet_pointwise_fixed
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∃ W ≥ (0 : ℝ), ∀ x,
      Real.exp x ≤ angularAllOrdersCap A → ∀ v u i j,
      let J := iteratedDeriv k (fun y => orderedSG c A (Real.exp y) v u i j) x
      let B := Real.exp x * (1+|x|)^k
      ‖J‖ ≤ C * B * truncatedPole u (edgeFloor A (Real.exp x)) v ∧
      (1 - ⟪v.val, u.val⟫_ℝ) * ‖J‖ ≤ W * B := by
  obtain ⟨S,hS,h⟩ := exists_iteratedDeriv_exp_smallAngularMultiplier_le A c hCharge k
  obtain ⟨T,hT,hpole⟩ := pair_tree_uniform c
  obtain ⟨U,hU,hweighted⟩ := mixedRestBorn_bound c
  refine ⟨S*(c.mass^2*T), by positivity, S*U, by positivity, fun x hx v u i j => ?_⟩
  have hx' : Real.exp x < A.edge/2 :=
    (hx.trans (min_le_right _ _)).trans_lt (by linarith [A.small.2.1])
  let b := ⟪u.val, v.val⟫_ℝ
  let d := pairFraction u v
  let η := edgeFloor A (Real.exp x)
  let B := Real.exp x * (1+|x|)^k
  let F (y : ℝ) := Real.exp y * smallAngularMultiplier A b y
  have hb := (angle_fraction u v).1
  have hB : 0 ≤ B := by unfold B; positivity
  have hF : |iteratedDeriv k F x| ≤ S * B := by simpa [F, B, mul_assoc] using h b x hb
  dsimp only
  rw [iteratedDeriv_orderedSG_exp_small A c hCharge k hx', norm_smul, Real.norm_eq_abs]
  change |iteratedDeriv k F x| * ‖mixedRestBornKernel c v u i j‖ ≤
      S * (c.mass^2*T) * B * truncatedPole u η v ∧
    (1 - ⟪v.val, u.val⟫_ℝ) * (|iteratedDeriv k F x| * ‖mixedRestBornKernel c v u i j‖) ≤
      S * U * B
  constructor
  · unfold truncatedPole
    by_cases hen : η ≤ d
    · rw [ite_eq_left hen]
      have hd : 0 < d := (edgeFloor_pos A _).trans_le hen
      have hT' : d * ‖mixedRestBornKernel c v u i j‖ ≤ c.mass^2*T := by
        unfold mixedRestBornKernel
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), mul_left_comm d]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        simpa only [d, pairFraction, one_pow, one_mul] using hpole 1 one_pos u v ![sc, .inl j] ![sc, .inl i]
      have hTp : ‖mixedRestBornKernel c v u i j‖ ≤ (c.mass^2*T) * d⁻¹ := by
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ hd).mpr (by rwa [mul_comm])
      change _ ≤ S * (c.mass^2*T) * B * d⁻¹
      exact (mul_le_mul hF hTp (norm_nonneg _) (mul_nonneg hS hB)).trans_eq (by ring)
    · rw [ite_eq_right hen, mul_zero]
      have hlocal := smallAngularMultiplier_zero_local A hb hx' (hx.trans (min_le_left _ _))
        (lt_of_not_ge hen)
      have hZ : F =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hlocal] with y hy
        change smallAngularMultiplier A b y = 0 at hy
        simp [F, hy]
      rw [hZ.iteratedDeriv_eq k]
      simp
  · calc
      _ = |iteratedDeriv k F x| *
          ((1 - ⟪v.val, u.val⟫_ℝ) * ‖mixedRestBornKernel c v u i j‖) := by ring
      _ ≤ (S * B) * U := mul_le_mul hF (hweighted v u i j)
        (mul_nonneg (angularWeight_bounds v u).1 (norm_nonneg _)) (mul_nonneg hS hB)
      _ = _ := by ring

private theorem exists_orderedSGLogJet_control_fixed
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ S ≥ (0 : ℝ), ∃ W ≥ (0 : ℝ), ∀ x,
      Real.exp x ≤ angularAllOrdersCap A → ∃ R,
      let t := Real.exp x
      let B := t * (1+|x|)^k
      AngularEntryControl (orderedSGLogJet A c k x) R (S * B * (1+(Real.log (2/t))^2)) (W*B) := by
  obtain ⟨C,hC,W,hW,h⟩ := exists_orderedSG_exp_logJet_pointwise_fixed A c hCharge k
  let L := |Real.log fractionPower + chiConstant A.χ|
  let K := 1 + 288 * (2+L)
  let M := phaseTwo.real univ
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨C*M*K,by positivity,W,hW,fun x hx => ?_⟩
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

private theorem exists_trialAngularHigherLogJet_fixed_envelope (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (k : ℕ)
    (hβ : ContDiff ℝ k (fun y => β (Real.exp y))) :
    ∃ E : ℝ → ℝ, Continuous E ∧ (∀ y, 0 ≤ E y) ∧
      ∀ y, Real.exp y ≤ angularAllOrdersCap A → ∀ v u i j,
        ‖trialAngularHigherLogJet A c β k y v u i j‖ ≤ E y := by
  obtain ⟨C,hC,_,_,hBare⟩ := exists_orderedSG_exp_logJet_pointwise_fixed A c hCharge k
  obtain ⟨D,hD,hBump⟩ := mixedRestBump_bound A c
  let q := iteratedDeriv k (fun y => Real.exp y * β (Real.exp y))
  let E (y : ℝ) := C * (Real.exp y * (1+|y|)^k) * (edgeFloor A (Real.exp y))⁻¹ + |q y| * D
  have hq : Continuous q := ((Real.contDiff_exp.of_le le_top).mul hβ).continuous_iteratedDeriv' k
  refine ⟨E,?_,?_,?_⟩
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

set_option maxHeartbeats 2800000 in
/-- Prescribed entry jets through order `m` lift to operator-norm jets on
the original angular column over the same small-log chart. -/
private theorem exists_trialAngularOperatorLogJets_fixed (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0))
    (m : ℕ) (hβLog : ContDiff ℝ m (fun y => β (Real.exp y))) :
    let a := angularAllOrdersCap A
    ∃ J : ℕ → ℝ → BoundedFibreKernel AngularIndex,
      (∀ x, J 0 x = trialMixedRestFibreKernel A c β hβ (physicalRestLogCentre c x)) ∧
      (∀ k ≤ m, ∀ x, Real.exp x < a → ∀ v u,
        (J k x).value v u = trialAngularHigherLogJet A c β k x v.1 u.1 v.2 u.2) ∧
      (∀ k < m, ∀ x, Real.exp x < a →
        HasDerivAt (fun y => (J k y).columnOperator (H := RestHilbert.E) angularPhase)
          ((J (k+1) x).columnOperator angularPhase) x) ∧
      ContDiffOn ℝ m (fun x => (J 0 x).columnOperator (H := RestHilbert.E) angularPhase)
        {x | Real.exp x < a} := by
  intro a
  have h (k : ℕ) (hk : k ≤ m) :=
    exists_trialAngularHigherLogJet_fixed_envelope A c hCharge β k
      (hβLog.of_le (by exact_mod_cast hk))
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
  exact ⟨J,hZero,fun k hk x hx => hVal k hk x hx.le,hD,
    contDiffOn_of_prescribed_logJets hOpen F m
      (fun k hk x hx => (hCont k hk x hx).continuousWithinAt) hD⟩

set_option maxHeartbeats 1200000 in
private theorem exists_trialAngularLogJet_schur_fixed (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (k : ℕ) :
    ∃ S ≥ (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ x, Real.exp x ≤ angularAllOrdersCap A →
      ∀ β : ℝ → ℝ,
      ∀ K : BoundedFibreKernel AngularIndex,
        (∀ v u, K.value v u = trialAngularHigherLogJet A c β k x v.1 u.1 v.2 u.2) →
        ‖K.columnOperator (H := RestHilbert.E) angularPhase‖ ≤
          9 * (S * (Real.exp x * (1+|x|)^k) * (1 + (Real.log (2 / Real.exp x))^2) +
            D * ‖iteratedDeriv k (fun y => Real.exp y * β (Real.exp y)) x‖) := by
  obtain ⟨S,hS,_,_,hOrd⟩ := exists_orderedSGLogJet_control_fixed A c hCharge k
  obtain ⟨D,hD,hBump⟩ := mixedRestBump_bound A c
  refine ⟨S,hS,phaseTwo.real univ * D,by positivity,?_⟩
  intro x hx β K hK
  obtain ⟨B,hc⟩ := hOrd x hx
  let F (v u : Angle) (i j : Hel) := iteratedDeriv k (fun y => orderedSG c A (Real.exp y) v u i j) x
  let q := iteratedDeriv k (fun y => Real.exp y * β (Real.exp y)) x
  let W := S * (Real.exp x * (1+|x|)^k) * (1 + (Real.log (2 / Real.exp x))^2)
  let H := W + phaseTwo.real univ * (‖q‖ * D)
  have hH : 0 ≤ 9 * H := by dsimp [H, W]; positivity
  have hb (v u : AngularIndex) : ‖K.value v u‖ ≤ ‖F v.1 u.1 v.2 u.2‖ + ‖q‖ * D := by
    rw [hK, trialAngularHigherLogJet]
    exact (norm_add_le _ _).trans (add_le_add_right
      ((norm_smul q _).trans_le (mul_le_mul_of_nonneg_left (hBump _ _ _ _) (norm_nonneg _))) _)
  have hr (v : AngularIndex) : (∫ u, ‖K.value v u‖ ∂angularPhase) ≤ 9 * H := by
    apply angularPhase_integral_le _ (K.measurable.comp (measurable_const.prodMk measurable_id)).norm
    · intro u
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact K.entry_le v u
    · intro j
      exact trialAngularLogJet_integral_le _ _ (‖q‖ * D) K.bound B W
        (K.measurable.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
        ((hc.meas v.2 j).comp (measurable_const.prodMk measurable_id))
        (fun u => K.entry_le v (u,j)) (fun u => hc.entry v.1 u v.2 j)
        (hc.row v.1 v.2 j) (fun u => hb v (u,j))
  have ht (u : AngularIndex) : (∫ v, ‖K.value v u‖ ∂angularPhase) ≤ 9 * H := by
    apply angularPhase_integral_le _ (K.measurable.comp (measurable_id.prodMk measurable_const)).norm
    · intro v
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact K.entry_le v u
    · intro i
      exact trialAngularLogJet_integral_le _ _ (‖q‖ * D) K.bound B W
        (K.measurable.comp ((measurable_id.prodMk measurable_const).prodMk measurable_const))
        ((hc.meas i u.2).comp (measurable_id.prodMk measurable_const))
        (fun v => K.entry_le (v,i) u) (fun v => hc.entry v u.1 i u.2)
        (hc.col u.1 i u.2) (fun v => hb (v,i) u)
  refine (K.norm_columnOperator_le_schur angularPhase hH hH (ae_of_all _ hr)
    (ae_of_all _ ht)).trans_eq ?_
  rw [← pow_two, Real.sqrt_sq hH]
  dsimp [H]
  ring

private theorem exists_trialAngularLogJet_price_bound (k : ℕ) :
    ∃ L ≥ (0 : ℝ), ∀ x ≤ (0 : ℝ),
      Real.exp x * (1+|x|)^k * (1+(Real.log (2/Real.exp x))^2) ≤ L := by
  let f (x : ℝ) := Real.exp x * (1+|x|)^k * (1+(Real.log (2/Real.exp x))^2)
  obtain ⟨d,hd⟩ := eventually_atBot.mp
    ((tendsto_trialAngularLogJet_price k).eventually (Iio_mem_nhds zero_lt_one))
  have hlog : Continuous (fun x : ℝ => Real.log (2 / Real.exp x)) :=
    (continuous_const.div Real.continuous_exp (fun x => (Real.exp_pos x).ne')).log
      (fun x => div_ne_zero (by norm_num) (Real.exp_pos x).ne')
  have hf : Continuous f := by
    unfold f
    exact (Real.continuous_exp.mul ((continuous_const.add continuous_abs).pow k)).mul
      (continuous_const.add (hlog.pow 2))
  obtain ⟨M,hM⟩ := (isCompact_Icc.image hf).bddAbove
  refine ⟨max 1 M,zero_le_one.trans (le_max_left _ _),?_⟩
  intro x hx
  by_cases hxd : x ≤ d
  · exact (hd x hxd).le.trans (le_max_left _ _)
  · exact (hM ⟨x,⟨(lt_of_not_ge hxd).le,hx⟩,rfl⟩).trans (le_max_right _ _)

private theorem exists_trialAngularOperatorLogJet_bounds_fixed (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ D ≥ (0 : ℝ), ∀ k ≤ m, ∀ x, Real.exp x < angularAllOrdersCap A →
      ∀ β : ℝ → ℝ, ‖iteratedDeriv k (fun y => Real.exp y * β (Real.exp y)) x‖ ≤ B * Real.exp x →
      ∀ K : BoundedFibreKernel AngularIndex,
        (∀ v u, K.value v u = trialAngularHigherLogJet A c β k x v.1 u.1 v.2 u.2) →
        ‖K.columnOperator (H := RestHilbert.E) angularPhase‖ ≤ D := by
  have hOne (k : ℕ) : ∃ D ≥ (0 : ℝ), ∀ x, Real.exp x < angularAllOrdersCap A →
      ∀ β : ℝ → ℝ, ‖iteratedDeriv k (fun y => Real.exp y * β (Real.exp y)) x‖ ≤ B * Real.exp x →
      ∀ K : BoundedFibreKernel AngularIndex,
        (∀ v u, K.value v u = trialAngularHigherLogJet A c β k x v.1 u.1 v.2 u.2) →
        ‖K.columnOperator (H := RestHilbert.E) angularPhase‖ ≤ D := by
    obtain ⟨S,hS,D,hD,h⟩ := exists_trialAngularLogJet_schur_fixed A c hCharge k
    obtain ⟨L,hL,hPrice⟩ := exists_trialAngularLogJet_price_bound k
    refine ⟨9 * (S * L + D * B),by positivity,?_⟩
    intro x hx β hβ K hK
    have he : Real.exp x ≤ 1 := hx.le.trans (angularAllOrdersCap_mem A).2
    have hx₀ := Real.exp_le_one_iff.mp he
    refine ((h x hx.le β K hK).trans (angularLogJet_price_le hD hβ)).trans ?_
    gcongr
    · exact hPrice x hx₀
    · exact mul_le_of_le_one_right hB he
  induction m with
  | zero =>
    obtain ⟨D,hD,h⟩ := hOne 0
    exact ⟨D,hD,fun k hk => by simpa only [Nat.eq_zero_of_le_zero hk] using h⟩
  | succ m ih =>
    obtain ⟨D,hD,h⟩ := ih
    obtain ⟨E,hE,h'⟩ := hOne (m+1)
    refine ⟨max D E,hD.trans (le_max_left _ _),?_⟩
    intro k hk x hx β hβ K hK
    rcases eq_or_lt_of_le hk with rfl | hk
    · exact (h' x hx β hβ K hK).trans (le_max_right _ _)
    · exact (h k (Nat.lt_succ_iff.mp hk) x hx β hβ K hK).trans (le_max_left _ _)

/-- All orders use the geometric angular chart. The norm constant for a
finite jet is uniform over every trial profile with the stated bounds. -/
theorem exists_trialAngularOperatorLogJets_allOrders (A : CollisionData) (c : Constants)
    (hCharge : OrderedChargeEquation c A) (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∃ D ≥ (0 : ℝ), ∀ (β : ℝ → ℝ)
      (hβ : ContinuousOn β (Ioi 0)) (_hβLog : ContDiff ℝ m (fun y => β (Real.exp y))),
      (∀ k ≤ m, ∀ x, x < 0 →
        ‖iteratedDeriv k (fun y => Real.exp y * β (Real.exp y)) x‖ ≤ B * Real.exp x) →
      ∃ J : ℕ → ℝ → BoundedFibreKernel AngularIndex,
        (∀ x, J 0 x = trialMixedRestFibreKernel A c β hβ (physicalRestLogCentre c x)) ∧
        (∀ k < m, ∀ x, Real.exp x < angularAllOrdersCap A →
          HasDerivAt (fun y => (J k y).columnOperator (H := RestHilbert.E) angularPhase)
            ((J (k+1) x).columnOperator angularPhase) x) ∧
        (∀ k ≤ m, ∀ x, Real.exp x < angularAllOrdersCap A →
          ‖(J k x).columnOperator (H := RestHilbert.E) angularPhase‖ ≤ D) ∧
        ContDiffOn ℝ m (fun x => (J 0 x).columnOperator (H := RestHilbert.E) angularPhase)
          {x | Real.exp x < angularAllOrdersCap A} := by
  obtain ⟨D,hD,h⟩ := exists_trialAngularOperatorLogJet_bounds_fixed A c hCharge m hB
  refine ⟨D,hD,?_⟩
  intro β hβ hβLog hProfile
  obtain ⟨J,hZero,hVal,hDerivative,hCont⟩ :=
    exists_trialAngularOperatorLogJets_fixed A c hCharge β hβ m hβLog
  refine ⟨J,hZero,hDerivative,?_,hCont⟩
  intro k hk x hx
  have hx₀ := Real.exp_lt_one_iff.mp (hx.trans_le (angularAllOrdersCap_mem A).2)
  exact h k hk x hx β (hProfile k hk x hx₀) (J k x) (hVal k hk x hx)

end QG.Scalar.Scattering
