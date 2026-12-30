import QG.Scalar.Scattering.PairComparison.PairPole
import QG.Scalar.Scattering.PairComparison.PairWeight
import QG.Scalar.Scattering.Collision.Angular.AngularFamily

/-! The actual ordered mixed pair and its nonconstant angular exponential
are bounded measurable Hilbert–Schmidt kernels on every positive fibre. -/

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel

local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- A single unit-mass constant works at all positive masses, with the
exact m² numerator. -/
theorem pair_tree_uniform (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m > (0 : ℝ), ∀ (u v : Angle) (i j : Spins 2),
      let r := (1 - ⟪u.val, v.val⟫_ℝ) / 2
      (r * (1 - r)) * ‖treeEntry c (opposite m u.val) (opposite m v.val) i j‖ ≤ m^2 * C := by
  obtain ⟨C, hC, h⟩ := pair_tree_pole c 1 one_pos
  refine ⟨C, hC, ?_⟩
  intro m hm u v i j r
  have he (w : Angle) : opposite m w.val = m • opposite 1 w.val := by
    funext a
    fin_cases a <;> simp [opposite, smul_smul, div_eq_mul_inv]
  rw [he, he, treeEntry_dilate c m hm, norm_smul, Real.norm_of_nonneg (sq_nonneg m), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h u v i j) (sq_nonneg m)

theorem orderedSG_bound (c : Constants) (A : CollisionData) (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, ∀ v u i j, ‖orderedSG c A t v u i j‖ ≤ C := by
  let m := c.mass * Real.sqrt t
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr ht)
  obtain ⟨C, _, hC⟩ := pair_tree_uniform c
  obtain ⟨B, hB, hb⟩ := ordered_weight_bound A t ht
  refine ⟨B * (m^2 * C), ?_⟩
  intro v u i j
  have hw := hb _ (angle_fraction u v).1
  have hT := hC m hm u v ![sc, .inl j] ![sc, .inl i]
  rw [orderedSG_reduction c A t ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  refine (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hT hB

theorem measurable_ordered_fibre (c : Constants) (A : CollisionData) (t : ℝ) (i j : Hel) :
    Measurable (fun z : Angle × Angle => orderedSG c A t z.1 z.2 i j) := by
    let e (z : Angle × Angle) : ℝ × Angle × Angle := (t, z)
    have he : Measurable e := measurable_const.prodMk measurable_id
    simpa only [Function.comp_def, e] using (measurable_orderedSG c A i j).comp he

theorem orderedSG_HS (c : Constants) (A : CollisionData) (t : ℝ) (ht : 0 < t) :
    angularHS (orderedSG c A t) := by
  obtain ⟨C, hc⟩ := orderedSG_bound c A t ht
  unfold angularHS
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  refine Integrable.of_bound ((measurable_ordered_fibre c A t i j).norm.pow_const 2).aestronglyMeasurable
    (C^2) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hc z.1 z.2 i j) 2

/-- Pointwise representatives for the unadjusted exponential in DeflectionLaw. -/
def orderedExponential (c : Constants) (A : CollisionData) (t : ℝ) : AngularKernel :=
  angularSeries (orderedSG c A t)

theorem orderedExponential_spec (c : Constants) (A : CollisionData) {t : ℝ} (ht : 0 < t) :
    angularExp (orderedSG c A t) (orderedExponential c A t) ∧
    angularHS (orderedExponential c A t) ∧
    ∀ v u i j, Summable (fun n : ℕ =>
      ‖Complex.I ^ (n + 1) * angularPower (orderedSG c A t) n v u i j / (n + 1).factorial‖) := by
  have hb := orderedSG_bound c A t ht
  exact ⟨angularExp_series hb, angularHS_series (measurable_ordered_fibre c A t) hb,
    summable_norm_angularSeries hb⟩

end QG.Scalar.Scattering
