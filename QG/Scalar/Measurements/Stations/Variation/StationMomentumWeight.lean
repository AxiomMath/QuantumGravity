import QG.Scalar.Geometry.Dirichlet.PerturbHolder

/-! A compact test multiplied by a coefficient of the momentum constraint. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel
open QG.Geometry (partialD_mul)
open QG.Scalar.Geometry
open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

open private holder_three_six from QG.Scalar.Geometry.Dirichlet.PerturbHolder

set_option autoImplicit false

def StationMomentumWeight (m : Function3) (R : ℝ) : Prop :=
  ContDiff ℝ 1 m ∧ (∀ x, |m x| ≤ R) ∧ MemLp m 3 volume ∧ lpNorm m 3 volume ≤ R ∧
    ∀ i, MemLp (partialD m i) 3 volume ∧ lpNorm (partialD m i) 3 volume ≤ R

theorem stationMomentum_weight :
    ∃ C > (0:ℝ), ∀ {R : ℝ}, 0 ≤ R → ∀ (m f : Function3), StationMomentumWeight m R →
      ContDiff ℝ 1 f → HasCompactSupport f →
      Real.sqrt (∫ x : Space3, (m x * f x)^2 + ∑ k : Axis, (partialD (m*f) k x)^2) ≤
        C * R * ∑ i, lpNorm (partialD f i) 2 volume := by
  let C := compactSobolevConstant
  have hC : 0 ≤ C := compactSobolevConstant_nonneg
  refine ⟨1+4*C, by positivity, ?_⟩
  intro R hR m f hm hf hk
  let _ := holder_three_six
  obtain ⟨hmDiff, hmBound, hm₃, hm₃Bound, hmDerivative⟩ := hm
  let D := ∑ i : Axis, lpNorm (partialD f i) 2 volume
  have hf₆ : MemLp f 6 volume := hf.continuous.memLp_of_hasCompactSupport hk
  have hf₆Bound : lpNorm f 6 volume ≤ C*D := compact_sobolev hf hk
  have hmNorm : ∀ᵐ x ∂(volume : Measure Space3), ‖m x‖ ≤ R :=
    .of_forall (fun x => by simpa only [Real.norm_eq_abs] using hmBound x)
  have hmInf : MemLp m ∞ volume :=
    memLp_top_of_bound hmDiff.continuous.aestronglyMeasurable R hmNorm
  have hmInfBound : lpNorm m ∞ volume ≤ R := by
    rw [← toReal_eLpNorm, eLpNorm_exponent_top hmInf.aestronglyMeasurable, ← ENNReal.toReal_ofReal hR]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hmNorm)
  have hValue : MemLp (m*f) 2 volume := hm₃.mul hf₆
  have hValueBound : lpNorm (m*f) 2 volume ≤ R*(C*D) :=
    (spatial_lpNorm_mul hm₃ hf₆).trans
      (mul_le_mul hm₃Bound hf₆Bound lpNorm_nonneg hR)
  have hGrad (i : Axis) : MemLp (partialD (m*f) i) 2 volume :=
    compact_partialD_memLp (hmDiff.mul hf) hk.mul_left 2 i
  have hGradBound (i : Axis) :
      lpNorm (partialD (m*f) i) 2 volume ≤ R * lpNorm (partialD f i) 2 volume + R*(C*D) := by
    have hProd : partialD (m*f) i = m * partialD f i + partialD m i * f := by
      funext x
      change partialD (fun y => m y * f y) i x = m x * partialD f i x + partialD m i x * f x
      simpa only [mul_comm (f x)] using
        partialD_mul (hmDiff.differentiable one_ne_zero x) (hf.differentiable one_ne_zero x) i
    have hi₂ := compact_partialD_memLp hf hk 2 i
    have hFirst : lpNorm (m*partialD f i) 2 volume ≤ R * lpNorm (partialD f i) 2 volume :=
      (spatial_lpNorm_mul hmInf hi₂).trans (mul_le_mul_of_nonneg_right hmInfBound lpNorm_nonneg)
    have hSecond : lpNorm (partialD m i*f) 2 volume ≤ R*(C*D) :=
      (spatial_lpNorm_mul (hmDerivative i).1 hf₆).trans
        (mul_le_mul (hmDerivative i).2 hf₆Bound lpNorm_nonneg hR)
    rw [hProd]
    exact (lpNorm_add_le (hmInf.mul hi₂) (by norm_num)).trans (add_le_add hFirst hSecond)
  let V := lpNorm (m*f) 2 volume
  let G (i : Axis) := lpNorm (partialD (m*f) i) 2 volume
  have hV : 0 ≤ V := lpNorm_nonneg
  have hG : 0 ≤ ∑ i, G i := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have hEnergy : (∫ x : Space3, (m x * f x)^2 + ∑ k : Axis, (partialD (m*f) k x)^2) =
      V^2 + ∑ k : Axis, (G k)^2 := by
    change (∫ x : Space3, ((m*f) x)^2 + ∑ k : Axis, (partialD (m*f) k x)^2) = _
    rw [integral_add hValue.integrable_sq (integrable_finsetSum _ fun i _ => (hGrad i).integrable_sq),
      integral_finsetSum _ (fun i _ => (hGrad i).integrable_sq), ← lpNorm_two_sq hValue.aestronglyMeasurable]
    refine congrArg (V^2 + ·) (Finset.sum_congr rfl fun i _ => ?_)
    exact (lpNorm_two_sq (hGrad i).aestronglyMeasurable).symm
  rw [hEnergy]
  calc
    Real.sqrt (V^2 + ∑ i, (G i)^2) ≤ V + ∑ i, G i := by
      apply le_of_sq_le_sq _ (add_nonneg hV hG)
      rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
      have hSum : (∑ i, (G i)^2) ≤ (∑ i, G i)^2 :=
        Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => lpNorm_nonneg
      nlinarith only [hSum, mul_nonneg hV hG]
    _ ≤ R*(C*D) + ∑ i : Axis, (R * lpNorm (partialD f i) 2 volume + R*(C*D)) :=
      add_le_add hValueBound (Finset.sum_le_sum fun i _ => hGradBound i)
    _ = (1+4*C)*R*D := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      change R*(C*D) + (R*D + R*(C*(3*D))) = _
      ring

end QG.Scalar.Measurements.Stations
