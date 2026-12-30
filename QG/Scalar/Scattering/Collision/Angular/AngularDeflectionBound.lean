import QG.Scalar.Scattering.Collision.Angular.AngularTree
import QG.Scalar.Scattering.Collision.Angular.AngularEdgeMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake

/-! Uniform deflection bounds and integrability of the scalar charge integrand. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace QG.Scalar.Scattering
open ScalarModel

local instance angularDeflectionFiniteMeasure : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem hStar_pos' : 0 < hStar := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))

theorem ordered_weight_away_zero (A : CollisionData) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ a, ∀ b : ℝ, |b| ≤ 1 →
      let r := (1 - b) / 2
      let d := r * (1 - r)
      let w := t * Real.sqrt (1 - d)
      let v₀ := d / (1 - d) ^ (3 / 2 : ℝ)
      let z := 4 * w / v₀
      let y := hStar * w
      let α := A.zeta (w / A.edge)
      let Q := if w ≤ A.edge then edgeQ A.χ w v₀ else 0
      |α * Q * (A.u y / y) + (1 - α) * (A.u z / z)| ≤ (C / t) * d := by
  obtain ⟨B, hB, hu⟩ := positive_u_bound A
  obtain ⟨η, hη, hη_le⟩ := edgeShort_lower A (half_pos ha) (le_max_left (a / 2) A.edge)
  let q : ℝ := (3 / 4 : ℝ) ^ (3 / 2 : ℝ)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  let P := 2 * B / hStar
  let R := B / 2
  have hP : 0 ≤ P := div_nonneg (by positivity) hStar_pos'.le
  have hR : 0 ≤ R := by positivity
  refine ⟨(P / η + R) / q, by positivity, ?_⟩
  intro t hat b hb r d w v₀ z y α Q
  have ht := ha.trans_le hat
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  have hr : 0 ≤ r ∧ r ≤ 1 := by dsimp [r]; constructor <;> linarith
  have hd : 0 ≤ d := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  have hd₁ : d ≤ 1 / 4 := by dsimp [d]; nlinarith [sq_nonneg (r - 1 / 2)]
  have hw : t / 2 ≤ w := by
    have h₁ : (1 / 2 : ℝ) ≤ Real.sqrt (1 - d) := Real.le_sqrt_of_sq_le (by linarith)
    simpa only [w, div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left h₁ ht.le
  have hw_pos : 0 < w := (half_pos ht).trans_le hw
  have hv : 0 ≤ v₀ := div_nonneg hd (Real.rpow_nonneg (by linarith) _)
  have hv_le : v₀ ≤ d / q := by
    apply div_le_div_of_nonneg_left hd hq
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  have hy_le : hStar * (t / 2) ≤ y := mul_le_mul_of_nonneg_left hw hStar_pos'.le
  have hy_pos : 0 < y := (mul_pos hStar_pos' (half_pos ht)).trans_le hy_le
  have hy : |A.u y / y| ≤ P / t := by
    rw [abs_div, abs_of_pos hy_pos]
    calc
      _ ≤ B / y := div_le_div_of_nonneg_right (hu y hy_pos) hy_pos.le
      _ ≤ B / (hStar * (t / 2)) := div_le_div_of_nonneg_left hB (mul_pos hStar_pos' (half_pos ht)) hy_le
      _ = _ := by dsimp [P]; ring
  have hz : |A.u z / z| ≤ (R / t) * v₀ := by
    by_cases hv₀ : v₀ = 0
    · simp [z, hv₀]
    have hz_pos : 0 < z := div_pos (by positivity) (lt_of_le_of_ne hv (Ne.symm hv₀))
    rw [show A.u z / z = A.u z * v₀ / (4 * w) from div_div_eq_mul_div _ _ _,
      abs_div, abs_mul, abs_of_nonneg hv, abs_of_pos (show (0 : ℝ) < 4 * w by positivity)]
    calc
      _ ≤ (B * v₀) / (4 * w) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hu z hz_pos) hv) (by positivity)
      _ ≤ (B * v₀) / (4 * (t / 2)) :=
        div_le_div_of_nonneg_left (mul_nonneg hB hv) (by positivity)
          (mul_le_mul_of_nonneg_left hw (by norm_num))
      _ = _ := by dsimp [R]; ring
  have hχ : 0 ≤ A.χ (2 * (w / A.edge)) ∧ A.χ (2 * (w / A.edge)) ≤ 1 := by
    let s := 2 * (w / A.edge)
    exact ⟨(A.step.2.1 _ (min_le_left 1 s)).symm.trans_le (A.step.1 (min_le_right 1 s)),
      (A.step.1 (le_max_left s 2)).trans_eq (A.step.2.2 _ (le_max_right s 2))⟩
  have hα : 0 ≤ α ∧ α ≤ 1 := by dsimp [α, CollisionData.zeta]; constructor <;> linarith [hχ.1, hχ.2]
  have hQ : |Q| ≤ v₀ / η := by
    by_cases hwe : w ≤ A.edge
    · have hw' : w ∈ Ioc 0 A.edge := ⟨hw_pos, hwe⟩
      have hηw : η ≤ edgeShort A w := hη_le w
        ⟨(div_le_div_of_nonneg_right hat (by norm_num : (0 : ℝ) ≤ 2)).trans hw,
          hwe.trans (le_max_right _ _)⟩
      change |(if w ≤ A.edge then edgeQ A.χ w v₀ else 0)| ≤ v₀ / η
      rw [ite_eq_left hwe]
      by_cases hvη : v₀ ≤ η
      · rw [edgeQ_zero A hw' (hvη.trans hηw), abs_zero]
        exact div_nonneg hv hη.le
      exact (edgeQ_bound A hw' v₀).trans ((le_div_iff₀ hη).mpr (by linarith))
    simpa [Q, hwe] using (div_nonneg hv hη.le)
  calc
    _ ≤ |α * Q * (A.u y / y)| + |(1 - α) * (A.u z / z)| := abs_add_le _ _
    _ ≤ (v₀ / η) * (P / t) + (R / t) * v₀ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hα.1, abs_of_nonneg (sub_nonneg.mpr hα.2)]
      apply add_le_add
      · calc
          _ ≤ (1 * (v₀ / η)) * (P / t) := by gcongr; exact hα.2
          _ = _ := by rw [one_mul]
      · calc
          _ ≤ 1 * ((R / t) * v₀) := by gcongr; exact sub_le_self _ hα.1
          _ = _ := one_mul _
    _ = ((P / η + R) / t) * v₀ := by ring
    _ ≤ ((P / η + R) / t) * (d / q) := mul_le_mul_of_nonneg_left hv_le (by positivity)
    _ = _ := by ring

/-- The actual ordered mixed kernel has a single pointwise bound on every
interval bounded away from zero, including its unbounded upper tail. -/
theorem orderedSG_bound_away_zero (c : Constants) (A : CollisionData) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ a, ∀ v u i j, ‖orderedSG c A t v u i j‖ ≤ C := by
  obtain ⟨C, hC, htree⟩ := pair_tree_uniform c
  obtain ⟨D, hD, hweight⟩ := ordered_weight_away_zero A a ha
  refine ⟨D * (c.mass ^ 2 * C), by positivity, ?_⟩
  intro t hat v u i j
  have ht := ha.trans_le hat
  let m := c.mass * Real.sqrt t
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr ht)
  have hmsq : m ^ 2 = c.mass ^ 2 * t := by dsimp [m]; rw [mul_pow, Real.sq_sqrt ht.le]
  have hw := hweight t hat _ (angle_fraction u v).1
  have hT := htree m hm u v ![sc, .inl j] ![sc, .inl i]
  rw [hmsq] at hT
  rw [orderedSG_reduction c A t ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  calc
    _ ≤ (D / t) * ((c.mass ^ 2 * t) * C) := mul_le_mul_of_nonneg_left hT (div_nonneg hD ht.le)
    _ = _ := by field_simp

theorem angularWeight_bounds (v u : Angle) :
    0 ≤ 1 - ⟪v.val, u.val⟫_ℝ ∧ 1 - ⟪v.val, u.val⟫_ℝ ≤ 2 := by
  have h := abs_le.mp (angle_fraction v u).1
  constructor <;> linarith [h.1, h.2]

/-- A bound on each angularly weighted series entry gives an explicit upper
bound on the deflection integral with the specified sphere measures. -/
theorem deflection_le_weighted_bound (T : AngularKernel) (t : ℝ) {C : ℝ}
    (h : ∀ v u i j, (1 - ⟪v.val, u.val⟫_ℝ) * ‖T v u i j‖ ≤ C) :
    deflection T t ≤ (t ^ 2)⁻¹ * (81 * C ^ 2 * phaseTwo.real univ ^ 2) := by
  let F (v u : Angle) := (1 - ⟪v.val, u.val⟫_ℝ) ^ 2 * ∑ i, ∑ j, ‖T v u i j‖ ^ 2
  have hf (v u : Angle) : ‖F v u‖ ≤ 81 * C ^ 2 := by
    rw [Real.norm_of_nonneg (by dsimp [F]; positivity)]
    dsimp only [F]
    simp only [Finset.mul_sum]
    calc
      _ ≤ ∑ _i : Hel, ∑ _j : Hel, C ^ 2 := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (angularWeight_bounds v u).1 (norm_nonneg _)) (h v u i j) 2
      _ = _ := by norm_num [Hel, Axis, Fintype.card_prod, ← mul_assoc]
  have hi (v : Angle) : ‖∫ u, F v u ∂phaseTwo‖ ≤ (81 * C ^ 2) * phaseTwo.real univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall (hf v))
  have ho : ‖∫ v, ∫ u, F v u ∂phaseTwo ∂phaseTwo‖ ≤
      ((81 * C ^ 2) * phaseTwo.real univ) * phaseTwo.real univ :=
    norm_integral_le_of_norm_le_const (Eventually.of_forall hi)
  change (t ^ 2)⁻¹ * (∫ v, ∫ u, F v u ∂phaseTwo ∂phaseTwo) ≤ _
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg t))
  exact ((le_abs_self _).trans ho).trans_eq (by ring)

/-- Away from zero the actual ordered deflection decays at least quadratically. -/
theorem orderedDeflection_bound_away_zero (c : Constants) (A : CollisionData) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ a, deflection (orderedExponential c A t) t ≤ C / t ^ 2 := by
  obtain ⟨B, hB, hb⟩ := orderedSG_bound_away_zero c A a ha
  let M := B * Real.exp (9 * phaseTwo.real univ * B)
  have hM : 0 ≤ M := mul_nonneg hB (Real.exp_nonneg _)
  refine ⟨81 * (2 * M) ^ 2 * phaseTwo.real univ ^ 2, by positivity, ?_⟩
  intro t ht
  rw [div_eq_inv_mul]
  refine deflection_le_weighted_bound _ _ fun v u i j => ?_
  exact mul_le_mul (angularWeight_bounds v u).2 (norm_angularSeries_le (hb t ht) v u i j)
    (norm_nonneg _) (by norm_num)

/-- The scalar charge integrand is integrable on every positive tail for every
positive external argument. No charge equation is used. -/
theorem integrableOn_orderedDeflection_Ioi (c : Constants) (A : CollisionData)
    {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    IntegrableOn (fun t => deflection (orderedExponential c A t) t / (t + z / hStar)) (Ioi a) := by
  obtain ⟨C, hC, hb⟩ := orderedDeflection_bound_away_zero c A a ha
  have hmajorant : IntegrableOn (fun t : ℝ => C / t ^ 3) (Ioi a) := by
    have hpow : IntegrableOn (fun t : ℝ => C * t ^ (-3 : ℝ)) (Ioi a) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) ha).const_mul C
    refine hpow.congr_fun ?_ measurableSet_Ioi
    intro t ht
    change C * t ^ (-3 : ℝ) = C / t ^ 3
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (ha.trans ht).le,
      Real.rpow_natCast, div_eq_mul_inv]
  have hm : Measurable (fun t => deflection (orderedExponential c A t) t / (t + z / hStar)) :=
    (measurable_ordered_deflection c A).div (measurable_id.add measurable_const)
  refine hmajorant.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht₀ : 0 < t := ha.trans ht
  have hz₀ : 0 < z / hStar := div_pos hz hStar_pos'
  rw [Real.norm_of_nonneg (div_nonneg (deflection_nonneg _ _) (by positivity))]
  calc
    _ ≤ (C / t ^ 2) / (t + z / hStar) :=
      div_le_div_of_nonneg_right (hb t ht.le) (by positivity)
    _ ≤ (C / t ^ 2) / t := div_le_div_of_nonneg_left (by positivity) ht₀ (by linarith)
    _ = _ := by rw [div_div, ← pow_succ]

private theorem angularWeight_triangle (v n u : Angle) :
    1 - ⟪v.val, u.val⟫_ℝ ≤ 2 * ((1 - ⟪v.val, n.val⟫_ℝ) + (1 - ⟪n.val, u.val⟫_ℝ)) := by
  have he (x y : Angle) : dist x y ^ 2 = 2 * (1 - ⟪x.val, y.val⟫_ℝ) := by
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real,
      mem_sphere_zero_iff_norm.mp x.property, mem_sphere_zero_iff_norm.mp y.property]
    ring
  have ht := pow_le_pow_left₀ dist_nonneg (dist_triangle v n u) 2
  nlinarith [he v u, he v n, he n u, sq_nonneg (dist v n - dist n u)]

theorem integrable_angularSlice_norm {B : AngularKernel} {R : ℝ}
    (hm : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hb : ∀ v u i j, ‖B v u i j‖ ≤ R) {f : Angle → Angle × Angle} (hf : Measurable f) (i j : Hel) :
    Integrable (fun n => ‖B (f n).1 (f n).2 i j‖) phaseTwo := by
  refine Integrable.of_bound ((hm i j).comp hf).norm.aestronglyMeasurable R ?_
  exact Eventually.of_forall fun n => by rw [norm_norm]; exact hb _ _ _ _

theorem angularMul_column_le {B D : AngularKernel} {R₁ R₂ S₁ S₂ : ℝ}
    (hmB : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hmD : ∀ i j, Measurable (fun z : Angle × Angle => D z.1 z.2 i j))
    (hB : ∀ v u i j, ‖B v u i j‖ ≤ R₁) (hD : ∀ v u i j, ‖D v u i j‖ ≤ R₂)
    (hcolB : ∀ u i j, (∫ v, ‖B v u i j‖ ∂phaseTwo) ≤ S₁)
    (hcolD : ∀ u i j, (∫ v, ‖D v u i j‖ ∂phaseTwo) ≤ S₂) (hS₁ : 0 ≤ S₁)
    (u : Angle) (i j : Hel) :
    (∫ v, ‖angularMul B D v u i j‖ ∂phaseTwo) ≤ 9 * (S₁ * S₂) := by
  let E (v n : Angle) (a : Hel) := ‖B v n i a‖ * ‖D n u a j‖
  have hR₁ : 0 ≤ R₁ := (norm_nonneg _).trans (hB u u i j)
  have hE (v n : Angle) (a : Hel) : ‖E v n a‖ ≤ R₁ * R₂ := by
    rw [Real.norm_of_nonneg (by dsimp [E]; positivity)]
    exact mul_le_mul (hB v n i a) (hD n u a j) (norm_nonneg _) hR₁
  have hm (a : Hel) : Measurable (fun z : Angle × Angle => E z.1 z.2 a) :=
    (hmB i a).norm.mul (((hmD a j).comp (measurable_snd.prodMk measurable_const)).norm)
  have hI : Integrable (Function.uncurry fun v n => ∑ a, E v n a) (phaseTwo.prod phaseTwo) :=
    integrable_finsetSum _ fun a _ => Integrable.of_bound (hm a).aestronglyMeasurable _
      (Eventually.of_forall fun z => hE z.1 z.2 a)
  have hrow (v : Angle) : Integrable (fun n => ∑ a, E v n a) phaseTwo :=
    integrable_finsetSum _ fun a _ => Integrable.of_bound
      ((hm a).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
      (Eventually.of_forall fun n => hE v n a)
  have hcol (n : Angle) (a : Hel) : Integrable (fun v => E v n a) phaseTwo :=
    Integrable.of_bound ((hm a).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable _
      (Eventually.of_forall fun v => hE v n a)
  have hbase : Integrable (fun v => ‖angularMul B D v u i j‖) phaseTwo :=
    integrable_angularSlice_norm (measurable_angularMul hmB hmD)
      (norm_angularMul_le hB hD) (measurable_id.prodMk measurable_const) i j
  have hDcol (a : Hel) : Integrable (fun n => S₁ * ‖D n u a j‖) phaseTwo :=
    (integrable_angularSlice_norm hmD hD (measurable_id.prodMk measurable_const) a j).const_mul S₁
  calc
    _ ≤ ∫ v, ∫ n, ∑ a, E v n a ∂phaseTwo ∂phaseTwo := by
      apply integral_mono hbase hI.integral_prod_left
      intro v
      exact norm_integral_le_of_norm_le (hrow v) (Eventually.of_forall fun n => by
        simpa only [E, norm_mul, Function.uncurry] using
          norm_sum_le Finset.univ (fun a => B v n i a * D n u a j))
    _ = ∫ n, ∫ v, ∑ a, E v n a ∂phaseTwo ∂phaseTwo := integral_integral_swap hI
    _ ≤ ∫ n, ∑ a : Hel, S₁ * ‖D n u a j‖ ∂phaseTwo := by
      apply integral_mono hI.integral_prod_right
        (integrable_finsetSum _ fun a _ => hDcol a)
      intro n
      change (∫ v, ∑ a, E v n a ∂phaseTwo) ≤ ∑ a, S₁ * ‖D n u a j‖
      rw [integral_finsetSum _ (fun a _ => hcol n a)]
      refine Finset.sum_le_sum fun a _ => ?_
      dsimp only [E]
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hcolB n i a) (norm_nonneg _)
    _ ≤ _ := by
      rw [integral_finsetSum _ (fun a _ => hDcol a)]
      calc
        _ ≤ ∑ _a : Hel, S₁ * S₂ := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hcolD u a j) hS₁
        _ = _ := by simp [Hel, Axis, Fintype.card_prod]

theorem angularMul_weighted_le {B D : AngularKernel} {R₁ R₂ S₁ S₂ W₁ W₂ : ℝ}
    (hmB : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hmD : ∀ i j, Measurable (fun z : Angle × Angle => D z.1 z.2 i j))
    (hB : ∀ v u i j, ‖B v u i j‖ ≤ R₁) (hD : ∀ v u i j, ‖D v u i j‖ ≤ R₂)
    (hrow : ∀ v i j, (∫ u, ‖B v u i j‖ ∂phaseTwo) ≤ S₁)
    (hcol : ∀ u i j, (∫ v, ‖D v u i j‖ ∂phaseTwo) ≤ S₂)
    (hwB : ∀ v u i j, (1 - ⟪v.val, u.val⟫_ℝ) * ‖B v u i j‖ ≤ W₁)
    (hwD : ∀ v u i j, (1 - ⟪v.val, u.val⟫_ℝ) * ‖D v u i j‖ ≤ W₂)
    (hW₁ : 0 ≤ W₁) (hW₂ : 0 ≤ W₂) (v u : Angle) (i j : Hel) :
    (1 - ⟪v.val, u.val⟫_ℝ) * ‖angularMul B D v u i j‖ ≤ 18 * (W₁ * S₂ + W₂ * S₁) := by
  let E (n : Angle) (a : Hel) := ‖B v n i a‖ * ‖D n u a j‖
  let G (n : Angle) (a : Hel) := 2 * (W₁ * ‖D n u a j‖ + W₂ * ‖B v n i a‖)
  have hR₁ : 0 ≤ R₁ := (norm_nonneg _).trans (hB u u i j)
  have hE (a : Hel) : Integrable (fun n => E n a) phaseTwo := by
    refine Integrable.of_bound
      ((((hmB i a).comp (measurable_const.prodMk measurable_id)).norm).mul
        (((hmD a j).comp (measurable_id.prodMk measurable_const)).norm)).aestronglyMeasurable (R₁ * R₂) ?_
    exact Eventually.of_forall fun n => by
      rw [Real.norm_of_nonneg (by dsimp [E]; positivity)]
      exact mul_le_mul (hB v n i a) (hD n u a j) (norm_nonneg _) hR₁
  have hBi (a : Hel) : Integrable (fun n => ‖B v n i a‖) phaseTwo :=
    integrable_angularSlice_norm hmB hB (measurable_const.prodMk measurable_id) i a
  have hDi (a : Hel) : Integrable (fun n => ‖D n u a j‖) phaseTwo :=
    integrable_angularSlice_norm hmD hD (measurable_id.prodMk measurable_const) a j
  have hG (a : Hel) : Integrable (fun n => G n a) phaseTwo :=
    (((hDi a).const_mul W₁).add ((hBi a).const_mul W₂)).const_mul 2
  have hterm (n : Angle) (a : Hel) : (1 - ⟪v.val, u.val⟫_ℝ) * E n a ≤ G n a := by
    calc
      _ ≤ (2 * ((1 - ⟪v.val, n.val⟫_ℝ) + (1 - ⟪n.val, u.val⟫_ℝ))) * E n a :=
        mul_le_mul_of_nonneg_right (angularWeight_triangle v n u) (by dsimp [E]; positivity)
      _ = 2 * (((1 - ⟪v.val, n.val⟫_ℝ) * ‖B v n i a‖) * ‖D n u a j‖ +
        ((1 - ⟪n.val, u.val⟫_ℝ) * ‖D n u a j‖) * ‖B v n i a‖) := by dsimp [E]; ring
      _ ≤ _ := by dsimp [G]; gcongr <;> first | exact hwB v n i a | exact hwD n u a j
  calc
    _ ≤ (1 - ⟪v.val, u.val⟫_ℝ) * ∫ n, ∑ a, E n a ∂phaseTwo := by
      apply mul_le_mul_of_nonneg_left _ (angularWeight_bounds v u).1
      exact norm_integral_le_of_norm_le (integrable_finsetSum _ fun a _ => hE a)
        (Eventually.of_forall fun n => by
          simpa only [E, norm_mul] using norm_sum_le Finset.univ (fun a => B v n i a * D n u a j))
    _ = ∫ n, (1 - ⟪v.val, u.val⟫_ℝ) * ∑ a, E n a ∂phaseTwo := by rw [integral_const_mul]
    _ ≤ ∫ n, ∑ a, G n a ∂phaseTwo := by
      refine integral_mono ((integrable_finsetSum _ fun a _ => hE a).const_mul _)
        (integrable_finsetSum _ fun a _ => hG a) fun n => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => hterm n a
    _ ≤ _ := by
      rw [integral_finsetSum _ (fun a _ => hG a)]
      calc
        _ ≤ ∑ _a : Hel, 2 * (W₁ * S₂ + W₂ * S₁) := by
          refine Finset.sum_le_sum fun a _ => ?_
          dsimp only [G]
          rw [integral_const_mul, integral_add ((hDi a).const_mul W₁) ((hBi a).const_mul W₂),
            integral_const_mul, integral_const_mul]
          gcongr <;> first | exact hcol u a j | exact hrow v i a
        _ = _ := by norm_num [Hel, Axis, Fintype.card_prod, ← mul_assoc]

/-- The angular weight can be propagated through the exponential series using
row and column integrals, even when the unweighted maximum is large. -/
theorem angularSeries_weighted_le {B : AngularKernel} {R S W : ℝ}
    (hm : ∀ i j, Measurable (fun z : Angle × Angle => B z.1 z.2 i j))
    (hB : ∀ v u i j, ‖B v u i j‖ ≤ R) (hS : 0 ≤ S) (hW : 0 ≤ W)
    (hrow : ∀ v i j, (∫ u, ‖B v u i j‖ ∂phaseTwo) ≤ S)
    (hcol : ∀ u i j, (∫ v, ‖B v u i j‖ ∂phaseTwo) ≤ S)
    (hweight : ∀ v u i j, (1 - ⟪v.val, u.val⟫_ℝ) * ‖B v u i j‖ ≤ W)
    (v u : Angle) (i j : Hel) :
    (1 - ⟪v.val, u.val⟫_ℝ) * ‖angularSeries B v u i j‖ ≤ W * Real.exp (36 * S) := by
  have hcolPow : ∀ n u i j, (∫ v, ‖angularPower B n v u i j‖ ∂phaseTwo) ≤ S * (9 * S) ^ n := by
    intro n
    induction n with
    | zero => simpa only [angularPower, pow_zero, mul_one] using hcol
    | succ n ih =>
      intro u i j
      rw [angularPower]
      exact (angularMul_column_le hm (measurable_angularPower hm n) hB (norm_angularPower_le hB n)
        hcol ih hS u i j).trans_eq (by rw [pow_succ]; ring)
  have hwPow : ∀ n v u i j, (1 - ⟪v.val, u.val⟫_ℝ) * ‖angularPower B n v u i j‖ ≤
      W * (36 * S) ^ n := by
    intro n
    induction n with
    | zero => simpa only [angularPower, pow_zero, mul_one] using hweight
    | succ n ih =>
      intro v u i j
      rw [angularPower]
      refine (angularMul_weighted_le hm (measurable_angularPower hm n) hB (norm_angularPower_le hB n)
        hrow (hcolPow n) hweight ih hW (by positivity) v u i j).trans ?_
      calc
        _ ≤ 18 * (W * (S * (36 * S) ^ n) + (W * (36 * S) ^ n) * S) := by
          gcongr
          linarith
        _ = _ := by rw [pow_succ]; ring
  let a (n : ℕ) := Complex.I ^ (n + 1) * angularPower B n v u i j / (n + 1).factorial
  let w := 1 - ⟪v.val, u.val⟫_ℝ
  have hw : 0 ≤ w := (angularWeight_bounds v u).1
  have hSum : HasSum (fun n : ℕ => W * ((36 * S) ^ n / n.factorial)) (W * Real.exp (36 * S)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (36 * S)).mul_left W
  have hterm (n : ℕ) : ‖(w : ℂ) * a n‖ ≤ W * ((36 * S) ^ n / n.factorial) := by
    simp only [a, norm_mul, norm_div, norm_pow, Complex.norm_I, one_pow, one_mul,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hw]
    rw [← mul_div_assoc, ← mul_div_assoc]
    have hfact : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    exact div_le_div₀ (by positivity) (hwPow n v u i j) (by positivity) hfact
  change w * ‖∑' n, a n‖ ≤ _
  rw [← Real.norm_of_nonneg hw, ← Complex.norm_real, ← norm_mul, ← tsum_mul_left]
  exact tsum_of_norm_bounded hSum hterm

def pairFraction (u v : Angle) : ℝ :=
  let r := (1 - ⟪u.val, v.val⟫_ℝ) / 2
  r * (1 - r)

theorem pairFraction_comm (u v : Angle) : pairFraction u v = pairFraction v u := by
  simp only [pairFraction, real_inner_comm u.val v.val]

def truncatedPole (u : Angle) (η : ℝ) (v : Angle) : ℝ :=
  if η ≤ pairFraction u v then (pairFraction u v)⁻¹ else 0

theorem truncatedPole_nonneg (u : Angle) {η : ℝ} (hη : 0 < η) (v : Angle) :
    0 ≤ truncatedPole u η v := by
  unfold truncatedPole
  split
  · rename_i h
    exact inv_nonneg.mpr (hη.le.trans h)
  · rfl

theorem truncatedPole_bound (u : Angle) {η : ℝ} (hη : 0 < η) (v : Angle) :
    truncatedPole u η v ≤ η⁻¹ := by
  unfold truncatedPole
  split
  · rename_i hv
    exact inv_anti₀ hη hv
  · exact inv_nonneg.mpr hη.le

theorem integrable_truncatedPole (u : Angle) {η : ℝ} (hη : 0 < η) :
    Integrable (truncatedPole u η) phaseTwo := by
  have hm : Measurable (pairFraction u) := by
    unfold pairFraction
    exact ((measurable_const.sub (measurable_const.inner measurable_subtype_coe)).div_const 2).mul
      (measurable_const.sub ((measurable_const.sub (measurable_const.inner measurable_subtype_coe)).div_const 2))
  have hF : Measurable (truncatedPole u η) :=
    hm.inv.piecewise (measurableSet_le measurable_const hm) measurable_const
  exact Integrable.of_bound hF.aestronglyMeasurable _ (Eventually.of_forall fun v => by
    rw [Real.norm_of_nonneg (truncatedPole_nonneg u hη v)]
    exact truncatedPole_bound u hη v)

theorem integral_truncatedPole_le (u : Angle) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    (∫ v, truncatedPole u η v ∂phaseTwo) ≤ phaseTwo.real univ * (1 + 288 * Real.log η⁻¹) := by
  let M := phaseTwo.real univ
  let L (s : ℝ) := phaseTwo.real {v | s ≤ truncatedPole u η v}
  have hI := integrable_truncatedPole u hη
  have hL : Antitone L := fun _ _ h => measureReal_mono (fun _ hv => h.trans hv)
  have hL₀ (s : ℝ) : 0 ≤ L s := ENNReal.toReal_nonneg
  have hLM (s : ℝ) : L s ≤ M := measureReal_mono (subset_univ _)
  have hi (a b : ℝ) : IntegrableOn L (Ioc a b) :=
    Integrable.of_bound hL.measurable.aestronglyMeasurable M (Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (hL₀ s)]
      exact hLM s)
  have hLinv (s : ℝ) (hs : 0 < s) : L s ≤ 288 * M * s⁻¹ := by
    have hsub : {v | s ≤ truncatedPole u η v} ⊆ {v | pairFraction u v ≤ s⁻¹} := by
      intro v hv
      change s ≤ truncatedPole u η v at hv
      unfold truncatedPole at hv
      split at hv
      · rename_i h
        have hx := inv_anti₀ hs hv
        simpa only [mem_ofPred_eq, inv_inv] using hx
      · exact (not_le_of_gt hs hv).elim
    exact (measureReal_mono hsub).trans
      ((phaseTwo_pair_caps_le u (inv_pos.mpr hs)).trans_eq (by dsimp [M]; ring))
  have hηinv : 1 ≤ η⁻¹ := one_le_inv₀ hη |>.2 hη₁
  have hIinv : IntervalIntegrable (fun s : ℝ => 288 * M * s⁻¹) volume 1 η⁻¹ :=
    ((intervalIntegrable_inv_iff.mpr (by rw [uIcc_of_le hηinv]; simp)).const_mul (288 * M))
  calc
    _ = ∫ s in Ioc 0 η⁻¹, L s := hI.integral_eq_integral_Ioc_meas_le
      (Eventually.of_forall (truncatedPole_nonneg u hη)) (Eventually.of_forall (truncatedPole_bound u hη))
    _ = (∫ s in Ioc 0 1, L s) + ∫ s in Ioc 1 η⁻¹, L s := by
      rw [← Ioc_union_Ioc_eq_Ioc zero_le_one hηinv,
        setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi 0 1) (hi 1 η⁻¹)]
    _ ≤ (∫ _ : ℝ in Ioc 0 1, M) + ∫ s in Ioc 1 η⁻¹, 288 * M * s⁻¹ :=
      add_le_add (setIntegral_mono_on (hi 0 1) (integrableOn_const (by simp [Real.volume_Ioc]))
        measurableSet_Ioc fun s _ => hLM s)
        (setIntegral_mono_on (hi 1 η⁻¹) hIinv.1 measurableSet_Ioc fun s hs => hLinv s (zero_lt_one.trans hs.1))
    _ = _ := by
      rw [← intervalIntegral.integral_of_le hηinv, intervalIntegral.integral_const_mul,
        integral_inv_of_pos zero_lt_one (inv_pos.mpr hη)]
      simp [M, Measure.real, Real.volume_Ioc, mul_add, mul_left_comm]
      ring

def fractionPower : ℝ := (3 / 4 : ℝ) ^ (3 / 2 : ℝ)

theorem fractionPower_pos : 0 < fractionPower := Real.rpow_pos_of_pos (by norm_num) _

def edgeFloor (A : CollisionData) (t : ℝ) : ℝ :=
  min 1 (fractionPower * Real.exp (-2 * (Real.log (2 / t)) ^ 2 + chiConstant A.χ))

theorem edgeFloor_pos (A : CollisionData) (t : ℝ) : 0 < edgeFloor A t :=
  lt_min one_pos (mul_pos fractionPower_pos (Real.exp_pos _))

theorem edgeFloor_le_short (A : CollisionData) {t w : ℝ} (ht : t ∈ Ioc 0 1)
    (hw : t / 2 ≤ w) (hwt : w ≤ t) : edgeFloor A t ≤ fractionPower * edgeShort A w := by
  have hw₀ := (half_pos ht.1).trans_le hw
  have hj : 0 ≤ Real.log (1 / w) := Real.log_nonneg ((one_le_div hw₀).2 (hwt.trans ht.2))
  have hlog : Real.log (1 / w) ≤ Real.log (2 / t) := by
    apply Real.log_le_log (by positivity)
    exact (one_div_le_one_div_of_le (half_pos ht.1) hw).trans_eq (by ring)
  have hsq := pow_le_pow_left₀ hj hlog 2
  apply (min_le_right _ _).trans
  apply mul_le_mul_of_nonneg_left _ fractionPower_pos.le
  apply Real.exp_le_exp.2
  linarith

theorem edgeFloor_log_le (A : CollisionData) (t : ℝ) :
    Real.log (edgeFloor A t)⁻¹ ≤
      2 * (Real.log (2 / t)) ^ 2 + |Real.log fractionPower + chiConstant A.χ| := by
  unfold edgeFloor
  by_cases h : (1 : ℝ) ≤ fractionPower * Real.exp (-2 * (Real.log (2 / t)) ^ 2 + chiConstant A.χ)
  · rw [min_eq_left h, inv_one, Real.log_one]
    positivity
  · rw [min_eq_right (le_of_not_ge h), Real.log_inv,
      Real.log_mul fractionPower_pos.ne' (Real.exp_ne_zero _), Real.log_exp]
    linarith [neg_le_abs (Real.log fractionPower + chiConstant A.χ)]

theorem mul_log_two_div_sq_le {t : ℝ} (ht : t ∈ Ioc 0 1) :
    t * (Real.log (2 / t)) ^ 2 ≤ 4 := by
  let j := Real.log (2 / t)
  have hj : 0 ≤ j := Real.log_nonneg ((le_div_iff₀ ht.1).2 (by linarith [ht.2]))
  have htj := Real.quadratic_le_exp_of_nonneg hj
  change 1 + j + j ^ 2 / 2 ≤ Real.exp (Real.log (2 / t)) at htj
  rw [Real.exp_log (div_pos two_pos ht.1)] at htj
  have hh : j ^ 2 / 2 ≤ 2 / t := by linarith
  have he := (le_div_iff₀ ht.1).1 hh
  change t * j ^ 2 ≤ 4
  linarith

/-- The scalar running-charge multiplier of every nonscalar pair entry,
with the signed low-energy cutoff. -/
def pairChargeMultiplier (A : CollisionData) (t b : ℝ) : ℝ :=
  let r := (1-b)/2
  let d := r*(1-r)
  let w := t * Real.sqrt (1-d)
  let v := d / (1-d) ^ (3/2 : ℝ)
  let z := 4*w/v
  let y := hStar*w
  let α := A.zeta (w/A.edge)
  let Q := if w ≤ A.edge then edgeQ A.χ w v else 0
  α * Q * (A.u y/y) + (1-α) * (A.u z/z)

/-- At low mass the nonscalar multiplier is bounded by two and vanishes
below the common short-edge transfer floor. -/
theorem pairChargeMultiplier_small (A : CollisionData) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) a, ∀ b, |b| ≤ 1 →
      let r := (1-b)/2
      |pairChargeMultiplier A t b| ≤ if edgeFloor A t ≤ r*(1-r) then 2 else 0 := by
  have hnear : ∀ᶠ y in 𝓝[>] (0 : ℝ), A.u y / y < 2 :=
    A.positive.2.2.2.2.1.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
  obtain ⟨ε, hε, hcharge⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hnear
  let a := min 1 (min (A.edge / 2) (ε / hStar))
  have ha := lt_min one_pos (lt_min (half_pos A.small.2.1) (div_pos hε hStar_pos'))
  refine ⟨a, ⟨ha, min_le_left _ _⟩, ?_⟩
  intro t ht b hb
  have ht₁ : t ≤ 1 := ht.2.trans (min_le_left _ _)
  have htE : t ≤ A.edge / 2 := ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htε : t ≤ ε / hStar := ht.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  let r := (1 - b) / 2
  let d := r * (1 - r)
  let w := t * Real.sqrt (1 - d)
  let v₀ := d / (1 - d) ^ (3 / 2 : ℝ)
  let y := hStar * w
  have hr : 0 ≤ r ∧ r ≤ 1 := by
    dsimp only [r]
    exact ⟨by linarith [(abs_le.mp hb).2], by linarith [(abs_le.mp hb).1]⟩
  have hd₀ : 0 ≤ d := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  have hd₁ : d ≤ 1 / 4 := by dsimp [d]; nlinarith [sq_nonneg (r - 1 / 2)]
  have hw : t / 2 ≤ w := by
    have h : (1 / 2 : ℝ) ≤ Real.sqrt (1 - d) := Real.le_sqrt_of_sq_le (by linarith)
    simpa only [w, div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left h ht.1.le
  have hwt : w ≤ t :=
    mul_le_of_le_one_right ht.1.le (Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩)
  have hwpos : 0 < w := (half_pos ht.1).trans_le hw
  have hwe : w ≤ A.edge := hwt.trans (htE.trans (half_le_self A.small.2.1.le))
  have hα : A.zeta (w / A.edge) = 1 := by
    have h : 2 * (w / A.edge) ≤ 1 := by
      rw [← mul_div_assoc]
      exact (div_le_one A.small.2.1).2 (by linarith [hwt, htE])
    rw [CollisionData.zeta, A.step.2.1 _ h, sub_zero]
  have hy : y ∈ Ioc 0 ε := ⟨mul_pos hStar_pos' hwpos, by
    rw [show y = w * hStar by dsimp [y]; ring]
    exact (le_div_iff₀ hStar_pos').1 (hwt.trans htε)⟩
  have hyweight : |A.u y / y| ≤ 2 := by
    rw [abs_of_pos (div_pos (A.positive.2.2.1 y hy.1) hy.1)]
    exact (hcharge hy).le
  have hQ := edgeQ_bound A ⟨hwpos, hwe⟩ v₀
  have hv_le : v₀ ≤ d / fractionPower := by
    apply div_le_div_of_nonneg_left hd₀ fractionPower_pos
    exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
  change |A.zeta (w / A.edge) * (if w ≤ A.edge then edgeQ A.χ w v₀ else 0) *
    (A.u y / y) + (1 - A.zeta (w / A.edge)) *
      (A.u (4 * w / v₀) / (4 * w / v₀))| ≤ if edgeFloor A t ≤ d then 2 else 0
  rw [hα, ite_eq_left hwe, one_mul, sub_self, zero_mul, add_zero, abs_mul]
  by_cases he : edgeFloor A t ≤ d
  · rw [ite_eq_left he]
    exact (mul_le_mul hQ hyweight (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · have hx : v₀ ≤ edgeShort A w := hv_le.trans
      ((div_le_iff₀ fractionPower_pos).2
        ((le_of_not_ge he).trans ((edgeFloor_le_short A ⟨ht.1, ht₁⟩ hw hwt).trans_eq (mul_comm _ _))))
    rw [edgeQ_zero A ⟨hwpos, hwe⟩ hx, abs_zero, zero_mul, ite_eq_right he]

/-- Multiplying a physical pair tree with the common cutoff preserves its
truncated pole bound. The angular cosine may use either leg on each side. -/
theorem norm_pairTree_mul_charge_small {A : CollisionData} {a : ℝ}
    (hcap : ∀ t ∈ Ioc (0 : ℝ) a, ∀ b, |b| ≤ 1 →
      let r := (1-b)/2
      |pairChargeMultiplier A t b| ≤ if edgeFloor A t ≤ r*(1-r) then 2 else 0)
    {t b C : ℝ} (ht : t ∈ Ioc (0 : ℝ) a) (hb : |b| ≤ 1)
    (u v : Angle) (hfrac : ((1-b)/2)*(1-(1-b)/2) = pairFraction u v)
    (T : ℂ) (hT : pairFraction u v * ‖T‖ ≤ C * t) :
    ‖T * (pairChargeMultiplier A t b : ℂ)‖ ≤ 2 * C * t * truncatedPole u (edgeFloor A t) v := by
  have hW := hcap t ht b hb
  dsimp only at hW
  rw [hfrac] at hW
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, truncatedPole]
  by_cases h : edgeFloor A t ≤ pairFraction u v
  · have hp := (edgeFloor_pos A t).trans_le h
    rw [ite_eq_left h] at hW ⊢
    calc
      _ ≤ ‖T‖ * 2 := mul_le_mul_of_nonneg_left hW (norm_nonneg _)
      _ ≤ (C * t / pairFraction u v) * 2 :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).2 (by rwa [mul_comm])) (by norm_num)
      _ = _ := by ring
  · rw [ite_eq_right h] at hW ⊢
    exact (mul_le_mul_of_nonneg_left hW (norm_nonneg _)).trans_eq (by simp)

private theorem orderedSG_truncatedPole_bound (c : Constants) (A : CollisionData) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) a, ∀ v u i j,
      ‖orderedSG c A t v u i j‖ ≤ C * t * truncatedPole u (edgeFloor A t) v := by
  obtain ⟨C, hC, htree⟩ := pair_tree_uniform c
  obtain ⟨a, ha, hcap⟩ := pairChargeMultiplier_small A
  refine ⟨a, ha, 2 * (c.mass ^ 2 * C), by positivity, ?_⟩
  intro t ht v u i j
  let m := c.mass * Real.sqrt t
  let T := treeEntry c (opposite m u.val) (opposite m v.val) ![sc, .inl j] ![sc, .inl i]
  have hm : m ^ 2 = c.mass ^ 2 * t := by dsimp [m]; rw [mul_pow, Real.sq_sqrt ht.1.le]
  have hT : pairFraction u v * ‖T‖ ≤ m ^ 2 * C :=
    htree m (mul_pos (planck_pos c) (Real.sqrt_pos.mpr ht.1)) u v _ _
  rw [hm, mul_right_comm] at hT
  rw [orderedSG_reduction c A t ht.1]
  exact norm_pairTree_mul_charge_small hcap ht (angle_fraction u v).1 u v rfl T hT

/-- Both angular integrals of each helicity entry are bounded by
`S * t * (1 + log (2 / t) ^ 2)` at low mass, uniformly in the fixed direction. -/
theorem orderedSG_integral_bounds_small_log (c : Constants) (A : CollisionData) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∃ S : ℝ, 0 ≤ S ∧ ∀ t ∈ Ioc (0 : ℝ) a,
      (∀ v i j, (∫ u, ‖orderedSG c A t v u i j‖ ∂phaseTwo) ≤ S * (t * (1 + (Real.log (2 / t)) ^ 2))) ∧
      (∀ u i j, (∫ v, ‖orderedSG c A t v u i j‖ ∂phaseTwo) ≤ S * (t * (1 + (Real.log (2 / t)) ^ 2))) := by
  obtain ⟨a, ha, C, hC, hb⟩ := orderedSG_truncatedPole_bound c A
  let L := |Real.log fractionPower + chiConstant A.χ|
  let K := 1 + 288 * (2 + L)
  let M := phaseTwo.real univ
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  refine ⟨a, ha, C * M * K, by positivity, ?_⟩
  intro t ht
  let η := edgeFloor A t
  let j := Real.log (2 / t)
  have hη : 0 < η := edgeFloor_pos A t
  have hη₁ : η ≤ 1 := min_le_left _ _
  have hlog : 1 + 288 * Real.log η⁻¹ ≤ K * (1 + j ^ 2) := by
    have h : Real.log η⁻¹ ≤ 2 * j ^ 2 + L := edgeFloor_log_le A t
    have hL : 0 ≤ L := abs_nonneg _
    dsimp only [K]
    nlinarith [mul_nonneg hL (sq_nonneg j)]
  have hmaj (u : Angle) :
      (∫ v, (C * t) * truncatedPole u η v ∂phaseTwo) ≤ (C * M * K) * (t * (1 + j ^ 2)) := by
    rw [integral_const_mul]
    calc
      _ ≤ (C * t) * (M * (1 + 288 * Real.log η⁻¹)) :=
        mul_le_mul_of_nonneg_left (integral_truncatedPole_le u hη hη₁) (by positivity [ht.1])
      _ = (C * t * M) * (1 + 288 * Real.log η⁻¹) := by ring
      _ ≤ (C * t * M) * (K * (1 + j ^ 2)) := mul_le_mul_of_nonneg_left hlog (by positivity [ht.1])
      _ = _ := by ring
  obtain ⟨R, hR⟩ := orderedSG_bound c A t ht.1
  have hf := measurable_ordered_fibre c A t
  constructor
  · intro v i j
    refine (integral_mono (integrable_angularSlice_norm hf hR (measurable_const.prodMk measurable_id) i j)
      ((integrable_truncatedPole v hη).const_mul (C * t)) (fun u => ?_)).trans (hmaj v)
    change ‖orderedSG c A t v u i j‖ ≤ C * t * truncatedPole v (edgeFloor A t) u
    simpa only [truncatedPole, pairFraction_comm u v] using hb t ht v u i j
  · intro u i j
    exact (integral_mono (integrable_angularSlice_norm hf hR (measurable_id.prodMk measurable_const) i j)
      ((integrable_truncatedPole u hη).const_mul (C * t)) (fun v => hb t ht v u i j)).trans (hmaj u)

/-- The two unweighted angular integrals of each helicity entry are uniformly
bounded at low mass. -/
theorem orderedSG_integral_bounds_small (c : Constants) (A : CollisionData) :
    ∃ a > (0 : ℝ), ∃ S : ℝ, 0 ≤ S ∧ ∀ t ∈ Ioc (0 : ℝ) a,
      (∀ v i j, (∫ u, ‖orderedSG c A t v u i j‖ ∂phaseTwo) ≤ S) ∧
      (∀ u i j, (∫ v, ‖orderedSG c A t v u i j‖ ∂phaseTwo) ≤ S) := by
  obtain ⟨a, ha, S, hS, h⟩ := orderedSG_integral_bounds_small_log c A
  refine ⟨a, ha.1, S * 5, by positivity, ?_⟩
  intro t ht
  obtain ⟨hrow, hcol⟩ := h t ht
  have ht₁ := ht.2.trans ha.2
  have hlog := mul_log_two_div_sq_le ⟨ht.1, ht₁⟩
  have hcost : t * (1 + (Real.log (2 / t)) ^ 2) ≤ 5 := by linarith
  exact ⟨fun v i j => (hrow v i j).trans (mul_le_mul_of_nonneg_left hcost hS),
    fun u i j => (hcol u i j).trans (mul_le_mul_of_nonneg_left hcost hS)⟩

/-- A first-order bound on the deflection-weighted ordered kernel at zero is
sufficient for integrability of the full charge integrand. -/
theorem integrableOn_orderedDeflection_of_weighted_kernel (c : Constants) (A : CollisionData)
    {z a W : ℝ} (hz : 0 < z) (ha : 0 < a) (hW : 0 ≤ W)
    (hweight : ∀ t ∈ Ioc (0 : ℝ) a, ∀ v u i j,
      (1 - ⟪v.val, u.val⟫_ℝ) * ‖orderedSG c A t v u i j‖ ≤ W * t) :
    IntegrableOn (fun t => deflection (orderedExponential c A t) t / (t + z / hStar)) (Ioi 0) := by
  obtain ⟨b, hb, S, hS, hs⟩ := orderedSG_integral_bounds_small c A
  let e := min a b
  have he : 0 < e := lt_min ha hb
  let P := 81 * (W * Real.exp (36 * S)) ^ 2 * phaseTwo.real univ ^ 2
  have hP : 0 ≤ P := by positivity
  have hdef (t : ℝ) (ht : t ∈ Ioc 0 e) : deflection (orderedExponential c A t) t ≤ P := by
    have hta : t ∈ Ioc 0 a := ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
    have htb : t ∈ Ioc 0 b := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    obtain ⟨R, hR⟩ := orderedSG_bound c A t ht.1
    obtain ⟨hrow, hcol⟩ := hs t htb
    have hWt : 0 ≤ W * t := mul_nonneg hW ht.1.le
    have hw (v u : Angle) (i j : Hel) :
        (1 - ⟪v.val, u.val⟫_ℝ) * ‖orderedExponential c A t v u i j‖ ≤
          (W * t) * Real.exp (36 * S) :=
      angularSeries_weighted_le (measurable_ordered_fibre c A t) hR hS hWt hrow hcol
        (hweight t hta) v u i j
    refine (deflection_le_weighted_bound _ _ hw).trans_eq ?_
    dsimp only [P]
    field_simp [ht.1.ne']
  let f (t : ℝ) := deflection (orderedExponential c A t) t / (t + z / hStar)
  have hm : Measurable f := (measurable_ordered_deflection c A).div (measurable_id.add measurable_const)
  have hz₀ := div_pos hz hStar_pos'
  have hlocal : IntegrableOn f (Ioc 0 e) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (P / (z / hStar)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    dsimp only [f]
    rw [Real.norm_of_nonneg (div_nonneg (deflection_nonneg _ _) (add_nonneg ht.1.le hz₀.le))]
    calc
      _ ≤ P / (t + z / hStar) := div_le_div_of_nonneg_right (hdef t ht) (add_nonneg ht.1.le hz₀.le)
      _ ≤ _ := div_le_div_of_nonneg_left hP hz₀ (by linarith [ht.1])
  have hu : Ioc (0 : ℝ) e ∪ Ioi e = Ioi 0 := by
    ext t
    simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · exact he.trans ht
    · intro ht
      rcases le_or_gt t e with h | h
      · exact Or.inl ⟨ht, h⟩
      · exact Or.inr h
  rw [← hu]
  exact hlocal.union (integrableOn_orderedDeflection_Ioi c A he hz)


end QG.Scalar.Scattering
