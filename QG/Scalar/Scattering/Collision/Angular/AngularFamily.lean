import QG.Scalar.Scattering.PhaseSpace.PairMeasurable
import QG.Scalar.Scattering.Collision.Angular.Series

/-! Joint measurability of the ordered angular series and its deflection. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

local instance : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem measurable_ordered_series (c : Constants) (A : CollisionData) (i j : Hel) :
    Measurable (fun z : ℝ × Angle × Angle =>
      angularSeries (orderedSG c A z.1) z.2.1 z.2.2 i j) := by
  have hpower : ∀ n i j, Measurable (fun z : ℝ × Angle × Angle =>
      angularPower (orderedSG c A z.1) n z.2.1 z.2.2 i j) := by
    intro n
    induction n with
    | zero => exact measurable_orderedSG c A
    | succ n ih =>
      intro i j
      let e₁ (z : (ℝ × Angle × Angle) × Angle) := (z.1.1, z.1.2.1, z.2)
      let e₂ (z : (ℝ × Angle × Angle) × Angle) := (z.1.1, z.2, z.1.2.2)
      have he₁ : Measurable e₁ :=
        measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd)
      have he₂ : Measurable e₂ :=
        measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd)
      have hterm : Measurable (fun z : (ℝ × Angle × Angle) × Angle =>
          ∑ a, orderedSG c A z.1.1 z.1.2.1 z.2 i a *
            angularPower (orderedSG c A z.1.1) n z.2 z.1.2.2 a j) :=
        Finset.measurable_fun_sum _ fun a _ =>
          ((measurable_orderedSG c A i a).comp he₁).mul ((ih a j).comp he₂)
      exact (hterm.stronglyMeasurable.integral_prod_right' (ν := phaseTwo)).measurable
  exact Measurable.tsum (fun n => (measurable_const.mul (hpower n i j)).div_const _)

theorem measurable_ordered_deflection (c : Constants) (A : CollisionData) :
    Measurable (fun t => deflection (angularSeries (orderedSG c A t)) t) := by
  let e (z : (ℝ × Angle) × Angle) := (z.1.1, z.1.2, z.2)
  have he : Measurable e :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hv : Measurable (fun z : (ℝ × Angle) × Angle => z.1.2.val) :=
    measurable_subtype_coe.comp measurable_fst.snd
  have hu : Measurable (fun z : (ℝ × Angle) × Angle => z.2.val) :=
    measurable_subtype_coe.comp measurable_snd
  have hweight : Measurable (fun z : (ℝ × Angle) × Angle =>
      (1 - ⟪z.1.2.val, z.2.val⟫_ℝ) ^ 2) :=
    (measurable_const.sub (hv.inner hu)).pow_const 2
  have hsum : Measurable (fun z : (ℝ × Angle) × Angle =>
      ∑ i, ∑ j, ‖angularSeries (orderedSG c A z.1.1) z.1.2 z.2 i j‖ ^ 2) :=
    Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      (((measurable_ordered_series c A i j).comp he).norm.pow_const 2)
  have hinner := (hweight.mul hsum).stronglyMeasurable.integral_prod_right' (ν := phaseTwo)
  have houter := hinner.integral_prod_right' (ν := phaseTwo)
  exact ((measurable_id.pow_const 2).inv).mul houter.measurable

theorem deflection_nonneg (T : AngularKernel) (t : ℝ) : 0 ≤ deflection T t := by
  unfold deflection
  refine mul_nonneg (inv_nonneg.mpr (sq_nonneg t)) (integral_nonneg fun v => ?_)
  exact integral_nonneg fun u =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)

end QG.Scalar.Scattering
