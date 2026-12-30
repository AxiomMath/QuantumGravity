import QG.Scalar.Scattering.Collision.Angular.AngularOperator
import QG.Scalar.Scattering.Collision.Angular.AngularDeflectionBound
import QG.Scalar.Scattering.Collision.Angular.Adjoint

/-! Schur and adjoint estimates for the angular fibre operators. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

namespace BoundedFibreKernel

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

private theorem norm_sq_eq_integral (f : Lp ℂ 2 μ) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (Eventually.of_forall fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm)

variable [IsFiniteMeasure μ]

private theorem act_sq_le (K : BoundedFibreKernel X) (f : Lp ℂ 2 μ) (x : X) :
    ‖K.act μ f x‖ ^ 2 ≤
      (∫ y, ‖K.value x y‖ ∂μ) * (∫ y, ‖K.value x y‖ * ‖f y‖ ^ 2 ∂μ) := by
  let w (y : X) := ‖K.value x y‖
  let U (y : X) := Real.sqrt (w y)
  let V (y : X) := U y * ‖f y‖
  have hwm : Measurable w := (K.measurable.comp (measurable_const.prodMk measurable_id)).norm
  have hw0 (y : X) : 0 ≤ w y := norm_nonneg _
  have hU (y : X) : U y ^ 2 = w y := Real.sq_sqrt (hw0 y)
  have hV (y : X) : V y ^ 2 = w y * ‖f y‖ ^ 2 := by
    dsimp only [V]
    rw [mul_pow, hU]
  have hf2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hU2 : MemLp U 2 μ := by
    refine (memLp_two_iff_integrable_sq hwm.sqrt.aestronglyMeasurable).2 ?_
    change Integrable (fun y => U y ^ 2) μ
    simp_rw [hU]
    exact Integrable.of_bound hwm.aestronglyMeasurable K.bound
      (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (hw0 y)]; exact K.entry_le x y)
  have hV2 : MemLp V 2 μ := by
    refine (memLp_two_iff_integrable_sq (hwm.sqrt.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f).norm)).2 ?_
    change Integrable (fun y => V y ^ 2) μ
    simp_rw [hV]
    refine ((hf2.const_mul K.bound).mono' ?_ (Eventually.of_forall fun y => ?_))
    · exact hwm.aestronglyMeasurable.mul hf2.aestronglyMeasurable
    · change ‖w y * ‖f y‖ ^ 2‖ ≤ K.bound * ‖f y‖ ^ 2
      rw [Real.norm_of_nonneg (mul_nonneg (hw0 y) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (K.entry_le x y) (sq_nonneg _)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := U) (g := V) (Eventually.of_forall fun y => Real.sqrt_nonneg _)
    (Eventually.of_forall fun y => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (by simpa using hU2) (by simpa using hV2)
  have hUV (y : X) : U y * V y = w y * ‖f y‖ := by
    change U y * (U y * ‖f y‖) = _
    rw [← mul_assoc, ← pow_two, hU]
  simp_rw [hUV, Real.rpow_two, hU, hV, ← Real.sqrt_eq_rpow] at hcs
  have hnorm : ‖K.act μ f x‖ ≤ ∫ y, w y * ‖f y‖ ∂μ := by
    unfold act
    simpa only [norm_mul, w] using norm_integral_le_integral_norm (μ := μ)
      (fun y => K.value x y * f y)
  refine (pow_le_pow_left₀ (norm_nonneg _) (hnorm.trans hcs) 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt (integral_nonneg hw0), Real.sq_sqrt (integral_nonneg fun y =>
    mul_nonneg (hw0 y) (sq_nonneg _))]

/-- The two-sided Schur estimate on a finite measure space. The entry bound
ensures the operator is defined, and the norm bound uses only the row and
column integrals. -/
theorem norm_operator_le_schur (K : BoundedFibreKernel X) {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hr : ∀ᵐ x ∂μ, (∫ y, ‖K.value x y‖ ∂μ) ≤ R)
    (hc : ∀ᵐ y ∂μ, (∫ x, ‖K.value x y‖ ∂μ) ≤ C) :
    ‖K.operator μ‖ ≤ Real.sqrt (R * C) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f => ?_
  have hf2 := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  let F (z : X × X) := ‖K.value z.1 z.2‖ * ‖f z.2‖ ^ 2
  have hF : Integrable F (μ.prod μ) := by
    refine ((hf2.const_mul K.bound).comp_snd μ).mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact K.measurable.norm.aestronglyMeasurable.mul hf2.aestronglyMeasurable.comp_snd
    · change ‖F z‖ ≤ K.bound * ‖f z.2‖ ^ 2
      rw [Real.norm_of_nonneg (by dsimp [F]; positivity)]
      exact mul_le_mul_of_nonneg_right (K.entry_le z.1 z.2) (sq_nonneg _)
  have hcol : (∫ y, ∫ x, F (x,y) ∂μ ∂μ) ≤ C * ‖f‖ ^ 2 := by
    rw [norm_sq_eq_integral μ f, ← integral_const_mul]
    refine integral_mono_ae hF.integral_prod_right (hf2.const_mul C) ?_
    filter_upwards [hc] with y hy
    change (∫ x, ‖K.value x y‖ * ‖f y‖ ^ 2 ∂μ) ≤ C * ‖f y‖ ^ 2
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)
  have hsq : ‖K.operator μ f‖ ^ 2 ≤ (R * C) * ‖f‖ ^ 2 := by
    rw [norm_sq_eq_integral μ (K.operator μ f)]
    calc
      _ ≤ ∫ x, R * (∫ y, F (x,y) ∂μ) ∂μ := by
        refine integral_mono_ae
          ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _))
          (hF.integral_prod_left.const_mul R) ?_
        filter_upwards [K.operator_ae_eq μ f, hr] with x hx hrow
        rw [hx]
        exact (K.act_sq_le μ f x).trans
          (mul_le_mul_of_nonneg_right hrow (integral_nonneg fun y => by dsimp [F]; positivity))
      _ = R * (∫ x, ∫ y, F (x,y) ∂μ ∂μ) := integral_const_mul _ _
      _ = R * (∫ y, ∫ x, F (x,y) ∂μ ∂μ) := by rw [integral_integral_swap hF]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hcol hR).trans_eq (by ring)
  rw [← Real.sq_sqrt (mul_nonneg hR hC), ← mul_pow] at hsq
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- A conjugate-transposed kernel induces the Hilbert space adjoint. -/
theorem operator_adjoint (K J : BoundedFibreKernel X)
    (h : ∀ x y, J.value y x = conj (K.value x y)) : (K.operator μ).adjoint = J.operator μ := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro f g
  have hf : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
  have hg : Integrable g μ := (Lp.memLp g).integrable (by norm_num)
  let F (z : X × X) := conj (f z.1) * K.value z.1 z.2 * g z.2
  have hF : Integrable F (μ.prod μ) := by
    refine ((hf.norm.mul_prod hg.norm).const_mul K.bound).mono' ?_ (Eventually.of_forall fun z => ?_)
    · exact ((Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable.comp_fst).mul
        K.measurable.aestronglyMeasurable).mul hg.aestronglyMeasurable.comp_snd
    · change ‖conj (f z.1) * K.value z.1 z.2 * g z.2‖ ≤ K.bound * (‖f z.1‖ * ‖g z.2‖)
      rw [norm_mul, norm_mul, Complex.norm_conj, ← mul_assoc, mul_comm K.bound]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (K.entry_le z.1 z.2) (norm_nonneg (f z.1))) (norm_nonneg (g z.2))
  calc
    ⟪J.operator μ f, g⟫_ℂ = ∫ y, ∫ x, F (x, y) ∂μ ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [J.operator_ae_eq μ f] with y hy
      rw [RCLike.inner_apply']
      change conj (J.operator μ f y) * g y = ∫ x, F (x,y) ∂μ
      rw [hy]
      change conj (∫ x, J.value y x * f x ∂μ) * g y = ∫ x, F (x,y) ∂μ
      rw [← integral_conj, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with x
      simp only [F, h x y, map_mul, Complex.conj_conj, mul_comm (K.value x y)]
    _ = ∫ x, ∫ y, F (x, y) ∂μ ∂μ := (integral_integral_swap hF).symm
    _ = ⟪f, K.operator μ g⟫_ℂ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [K.operator_ae_eq μ g] with x hx
      rw [RCLike.inner_apply']
      change (∫ y, F (x,y) ∂μ) = conj (f x) * K.operator μ g x
      rw [hx]
      simp only [F, act, mul_assoc, integral_const_mul]

end BoundedFibreKernel

local instance angularSchurFiniteMeasure : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem angularPhase_integral_le (f : AngularIndex → ℝ) (hm : Measurable f)
    {C D : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) (h : ∀ j : Hel, (∫ u, f (u,j) ∂phaseTwo) ≤ D) :
    (∫ x, f x ∂angularPhase) ≤ 9 * D := by
  have hf : Integrable f angularPhase := Integrable.of_bound hm.aestronglyMeasurable C
    (Eventually.of_forall hb)
  have hi (j : Hel) : Integrable (fun u => f (u,j)) phaseTwo :=
    Integrable.of_bound (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable C
      (Eventually.of_forall fun u => hb (u,j))
  change (∫ x, f x ∂phaseTwo.prod Measure.count) ≤ _
  rw [integral_prod f hf]
  simp_rw [integral_count]
  rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
  calc
    _ ≤ ∑ _j : Hel, D := Finset.sum_le_sum fun j _ => h j
    _ = _ := by simp [Fintype.card_prod, Hel, Axis]

/-- The canonical ordered generator has the two-sided small-mass Schur bound
with counting measure on both polarization indices. -/
theorem orderedGeneratorOperator_norm_le_small_log (c : Constants) (A : CollisionData) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ S : ℝ, 0 ≤ S ∧ ∀ t ∈ Ioc (0 : ℝ) a,
      ∀ ht : 0 < t, ‖orderedGeneratorOperator c A t ht‖ ≤
        (9 * S) * (t * (1 + (Real.log (2 / t)) ^ 2)) := by
  obtain ⟨a, ha, S, hS, h⟩ := orderedSG_integral_bounds_small_log c A
  refine ⟨a, ha, S, hS, ?_⟩
  intro t hta ht
  let K := orderedGeneratorFibre c A t ht
  let D := S * (t * (1 + (Real.log (2 / t)) ^ 2))
  have hD : 0 ≤ 9 * D := by dsimp only [D]; positivity
  have hr (x : AngularIndex) : (∫ y, ‖K.value x y‖ ∂angularPhase) ≤ 9 * D := by
    apply angularPhase_integral_le _
      (K.measurable.comp (measurable_const.prodMk measurable_id)).norm
    · intro y
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact K.entry_le x y
    · exact (h t hta).1 x.1 x.2
  have hc (y : AngularIndex) : (∫ x, ‖K.value x y‖ ∂angularPhase) ≤ 9 * D := by
    apply angularPhase_integral_le _
      (K.measurable.comp (measurable_id.prodMk measurable_const)).norm
    · intro x
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact K.entry_le x y
    · intro i
      exact (h t hta).2 y.1 i y.2
  refine (K.norm_operator_le_schur angularPhase hD hD (Eventually.of_forall hr)
    (Eventually.of_forall hc)).trans_eq ?_
  rw [← pow_two, Real.sqrt_sq hD]
  dsimp only [D]
  ring

/-- Exchanging the two directions and screen indices conjugates the actual
ordered pair kernel. -/
theorem orderedSG_conj_transpose (c : Constants) (A : CollisionData) {t : ℝ} (ht : 0 < t)
    (v u : Angle) (i j : Hel) : orderedSG c A t u v j i = conj (orderedSG c A t v u i j) := by
  let m := c.mass * Real.sqrt t
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.2 ht)
  have htot : total (opposite m u.val) = total (opposite m v.val) := by
    rw [opposite_total m hm u, opposite_total m hm v]
  change 2 * pairKernel A c false (opposite m v.val) (opposite m u.val) ![sc,.inl i] ![sc,.inl j] =
    conj (2 * pairKernel A c false (opposite m u.val) (opposite m v.val) ![sc,.inl j] ![sc,.inl i])
  rw [pairKernel_adjoint A c false _ _ _ _ htot, map_mul, map_ofNat]

/-- The reduced ordered kernel has real entries in the canonical polarizations. -/
theorem orderedSG_real (c : Constants) (A : CollisionData) {t : ℝ} (ht : 0 < t)
    (v u : Angle) (i j : Hel) : conj (orderedSG c A t v u i j) = orderedSG c A t v u i j := by
  rw [orderedSG_reduction c A t ht]
  rw [map_mul, Complex.conj_ofReal, treeEntry_real]

/-- The canonical ordered kernel is symmetric after exchanging the two
directions and the two polarizations together. -/
theorem orderedSG_transpose (c : Constants) (A : CollisionData) {t : ℝ} (ht : 0 < t)
    (v u : Angle) (i j : Hel) : orderedSG c A t u v j i = orderedSG c A t v u i j :=
  (orderedSG_conj_transpose c A ht v u i j).trans (orderedSG_real c A ht v u i j)

/-- The canonical bounded ordered generator is self-adjoint on every
positive-mass angular fibre. -/
theorem orderedGeneratorOperator_isSelfAdjoint (c : Constants) (A : CollisionData) (t : ℝ)
    (ht : 0 < t) : IsSelfAdjoint (orderedGeneratorOperator c A t ht) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  exact BoundedFibreKernel.operator_adjoint angularPhase _ _ fun x y =>
    orderedSG_conj_transpose c A ht x.1 y.1 x.2 y.2


end QG.Scalar.Scattering
