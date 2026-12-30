import QG.Geometry.Constraints.Morrey
import QG.Geometry.Constraints.Decay

/-! Point evaluation for fields whose value and first derivatives have weighted
Lebesgue `L^4` norms. The Morrey ball radius grows with the Japanese bracket. -/

noncomputable section
open MeasureTheory Metric Filter
open scoped ENNReal
namespace QG.Geometry
open ScalarModel

private def bracket (x : Space3) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

private theorem bracket_pos (x : Space3) : 0 < bracket x := by
  unfold bracket
  positivity

private theorem norm_le_bracket (x : Space3) : ‖x‖ ≤ bracket x := by
  unfold bracket
  apply Real.le_sqrt_of_sq_le
  linarith

private theorem bracket_le_add_dist (x y : Space3) : bracket x ≤ bracket y + dist y x := by
  have hn : ‖x‖ ≤ ‖y‖ + dist y x := by
    rw [dist_eq_norm, norm_sub_rev]
    exact norm_le_insert' _ _
  have hs : ‖x‖ ^ 2 ≤ (‖y‖ + dist y x) ^ 2 := by gcongr
  have hy : bracket y ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hprod := mul_nonneg (sub_nonneg.mpr (norm_le_bracket y)) (dist_nonneg (x := y) (y := x))
  unfold bracket at ⊢
  apply (Real.sqrt_le_left (add_nonneg (bracket_pos y).le dist_nonneg)).2
  nlinarith only [hs, hy, hprod]

private theorem half_bracket_le {x y : Space3}
    (hy : y ∈ ball x (bracket x / 2)) : bracket x / 2 ≤ bracket y := by
  have hd := mem_ball.mp hy
  linarith [bracket_le_add_dist x y]

private theorem local_four_le_weighted {g : Function3} (hg : Continuous g) (d : ℕ)
    (hw : MemLp (fun y => bracket y ^ d * g y) 4 volume) (x : Space3) :
    (eLpNorm g 4 (volume.restrict (ball x (bracket x / 2)))).toReal ≤
      ((bracket x / 2) ^ d)⁻¹ * (eLpNorm (fun y => bracket y ^ d * g y) 4 volume).toReal := by
  let q := bracket x / 2
  let μ : Measure Space3 := volume.restrict (ball x q)
  let G : Function3 := fun y => bracket y ^ d * g y
  let c := (q ^ d)⁻¹
  have hq : 0 < q := div_pos (bracket_pos x) (by norm_num)
  have hc : 0 < c := by dsimp [c]; positivity
  have hpoint : ∀ᵐ y ∂μ, ‖g y‖ ≤ ‖(c • G) y‖ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Space3))
      (show MeasurableSet (ball x q) from measurableSet_ball)] with y hy
    have hp : q ^ d ≤ bracket y ^ d := by
      gcongr
      exact half_bracket_le hy
    have hfactor : 1 ≤ c * bracket y ^ d := by
      calc
        1 = c * q ^ d := (inv_mul_cancel₀ (pow_ne_zero _ hq.ne')).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hp hc.le
    change ‖g y‖ ≤ ‖c * (bracket y ^ d * g y)‖
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hc.le,
      Real.norm_of_nonneg (pow_nonneg (bracket_pos y).le _), ← mul_assoc]
    exact (one_mul ‖g y‖).symm.le.trans (mul_le_mul_of_nonneg_right hfactor (norm_nonneg _))
  have hle : eLpNorm g 4 μ ≤ eLpNorm (c • G) 4 volume :=
    (eLpNorm_mono_ae hg.aestronglyMeasurable hpoint).trans
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  have hreal := ENNReal.toReal_mono (hw.const_smul c).eLpNorm_ne_top hle
  rw [eLpNorm_const_smul, ENNReal.toReal_mul] at hreal
  change (eLpNorm g 4 μ).toReal ≤ c * (eLpNorm G 4 volume).toReal
  simpa only [toReal_enorm, Real.norm_of_nonneg hc.le] using hreal

private theorem radius_rpow_mul_inv_pow {q : ℝ} (hq : 0 < q) (a : ℝ) (d : ℕ) :
    q ^ a * (q ^ d)⁻¹ = q ^ (a - (d : ℝ)) := by
  rw [Real.rpow_sub hq, Real.rpow_natCast, div_eq_mul_inv]

private theorem radius_rpow_eq_weight (d : ℕ) (x : Space3) :
    (bracket x / 2) ^ (-3 / 4 - (d : ℝ)) =
      weight (3 + 4 * d) x * (1 / 2 : ℝ) ^ (-3 / 4 - (d : ℝ)) := by
  rw [div_eq_mul_inv, Real.mul_rpow (bracket_pos x).le (by positivity), one_div]
  congr 1
  unfold bracket weight
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), Nat.cast_add, Nat.cast_mul]
  congr 1
  push_cast
  ring

/-- Weighted `L^4` control of a field and its first partial derivatives
gives pointwise decay of order `d + 3/4`. -/
theorem exists_weighted_evaluation_constant (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Function3), ContDiff ℝ 1 f →
      MemLp (fun x => Real.sqrt (1 + ‖x‖ ^ 2) ^ d * f x) 4 volume →
      (∀ i : Axis, MemLp (fun x => Real.sqrt (1 + ‖x‖ ^ 2) ^ (d + 1) * partialD f i x)
        4 volume) →
      ∀ x : Space3, ‖f x‖ ≤ weight (3 + 4 * d) x *
        (C * ((eLpNorm (fun x => Real.sqrt (1 + ‖x‖ ^ 2) ^ d * f x) 4 volume).toReal +
          ∑ i : Axis, (eLpNorm (fun x => Real.sqrt (1 + ‖x‖ ^ 2) ^ (d + 1) *
            partialD f i x) 4 volume).toReal)) := by
  obtain ⟨K, hK, hMorrey⟩ := exists_morrey_ball_constant
  refine ⟨K * (1 / 2 : ℝ) ^ (-3 / 4 - (d : ℝ)), by positivity, ?_⟩
  intro f hf hfield hder x
  let q := bracket x / 2
  have hq : 0 < q := div_pos (bracket_pos x) (by norm_num)
  have hc (i : Axis) : Continuous (partialD f i) :=
    (partialD_smooth (m := 0) (by simpa using hf) i).continuous
  let F := (eLpNorm (fun y => bracket y ^ d * f y) 4 volume).toReal
  let D (i : Axis) := (eLpNorm (fun y => bracket y ^ (d + 1) * partialD f i y) 4 volume).toReal
  have hF := local_four_le_weighted hf.continuous d hfield x
  have hD (i : Axis) := local_four_le_weighted (hc i) (d + 1) (hder i) x
  change ‖f x‖ ≤ _ * (_ * (F + ∑ i, D i))
  calc
    ‖f x‖ ≤ K *
        (q ^ (-3 / 4 : ℝ) * (eLpNorm f 4 (volume.restrict (ball x q))).toReal +
          q ^ (1 / 4 : ℝ) *
            ∑ i : Axis, (eLpNorm (partialD f i) 4 (volume.restrict (ball x q))).toReal) :=
      hMorrey f hf x q hq
    _ ≤ K * (q ^ (-3 / 4 : ℝ) * ((q ^ d)⁻¹ * F) +
        q ^ (1 / 4 : ℝ) * ∑ i : Axis, (q ^ (d + 1))⁻¹ * D i) := by
      gcongr
      exact hD _
    _ = K * (q ^ (-3 / 4 - (d : ℝ)) * (F + ∑ i, D i)) := by
      have he : (1 / 4 : ℝ) - ((d + 1 : ℕ) : ℝ) = -3 / 4 - (d : ℝ) := by push_cast; ring
      rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc, radius_rpow_mul_inv_pow hq,
        radius_rpow_mul_inv_pow hq, he, ← mul_add]
    _ = _ := by rw [radius_rpow_eq_weight]; ring

end QG.Geometry
