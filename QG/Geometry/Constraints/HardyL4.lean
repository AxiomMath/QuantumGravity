import QG.Geometry.Constraints.Kernel
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! A weighted Laplacian bound on real Schwartz functions. -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace LineDeriv

namespace QG.Geometry

open ScalarModel

private def bracketSq (x : Space3) : ℝ := 1 + ‖x‖ ^ 2

private theorem bracketSq_pos (x : Space3) : 0 < bracketSq x := by
  unfold bracketSq
  positivity

private theorem bracketSq_temperate : bracketSq.HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const 1).add (Function.hasTemperateGrowth_norm_sq Space3)

private theorem coord_temperate (i : Axis) : (fun x : Space3 => x i).HasTemperateGrowth :=
  (EuclideanSpace.proj i).hasTemperateGrowth

private theorem partialD_coord (i : Axis) (x : Space3) :
    partialD (fun y => y i) i x = 1 := by
  change fderiv ℝ (EuclideanSpace.proj i : Space3 → ℝ) x (axis i) = 1
  rw [ContinuousLinearMap.fderiv]
  simp [axis, EuclideanSpace.proj]

private theorem partialD_bracketSq (i : Axis) (x : Space3) :
    partialD bracketSq i x = 2 * x i := by
  unfold partialD bracketSq
  rw [fderiv_const_add, fderiv_norm_sq]
  simp [axis, EuclideanSpace.inner_single_right]

private theorem partialD_test_pow (f : Test) (i : Axis) (n : ℕ) (x : Space3) :
    partialD (fun y => f y ^ n) i x = n * f x ^ (n - 1) * partialD f i x := by
  rw [partialD, ((f.hasFDerivAt x).pow n).fderiv]
  simp [partialD, smul_eq_mul, nsmul_eq_mul]

private theorem fderiv_axis (g : Function3) (i : Axis) (x : Space3) :
    fderiv ℝ g x (axis i) = partialD g i x := rfl

private theorem integrable_temperate_mul {g : Space3 → ℝ} (hg : g.HasTemperateGrowth)
    (f : Test) : Integrable (fun x => g x * f x) := by
  rw [show (fun x => g x * f x) = ⇑(SchwartzMap.smulLeftCLM ℝ g f) from
    funext fun x => (SchwartzMap.smulLeftCLM_apply_apply hg f x).symm]
  exact (SchwartzMap.smulLeftCLM ℝ g f).integrable

def testCube (f : Test) : Test :=
  SchwartzMap.smulLeftCLM ℝ (fun x => f x ^ 2) f

theorem testCube_apply (f : Test) (x : Space3) : testCube f x = f x ^ 3 := by
  rw [testCube, SchwartzMap.smulLeftCLM_apply_apply (g := fun y => f y ^ 2)
    (f.hasTemperateGrowth.pow 2)]
  simp [smul_eq_mul, pow_succ]

private def weighted (f : Test) : Test := SchwartzMap.smulLeftCLM ℝ bracketSq f

private theorem weighted_apply (f : Test) (x : Space3) : weighted f x = bracketSq x * f x :=
  SchwartzMap.smulLeftCLM_apply_apply bracketSq_temperate f x

private def radialTerm (f : Test) (i : Axis) (x : Space3) : ℝ :=
  x i * f x ^ 3 * partialD f i x

private def energyTerm (f : Test) (i : Axis) (x : Space3) : ℝ :=
  bracketSq x * f x ^ 2 * partialD f i x ^ 2

private theorem integrable_quartic (f : Test) : Integrable (fun x => f x ^ 4) := by
  simpa only [pow_succ _ 3, Pi.pow_apply] using integrable_temperate_mul (f.hasTemperateGrowth.pow 3) f

private theorem integrable_radialTerm (f : Test) (i : Axis) : Integrable (radialTerm f i) :=
  integrable_temperate_mul ((coord_temperate i).mul (f.hasTemperateGrowth.pow 3)) (testD i f)

private theorem integrable_energyTerm (f : Test) (i : Axis) : Integrable (energyTerm f i) := by
  have h := integrable_temperate_mul
    ((bracketSq_temperate.mul (f.hasTemperateGrowth.pow 2)).mul (testD i f).hasTemperateGrowth)
    (testD i f)
  convert h using 1
  funext x
  simp only [energyTerm, Pi.mul_apply, Pi.pow_apply, testD_apply]
  ring

-- Integration by parts against the coordinate gives the contribution of the radial derivative.
private theorem radialTerm_integral (f : Test) (i : Axis) :
    (∫ x, radialTerm f i x) = - (1 / 4 : ℝ) * ∫ x, f x ^ 4 := by
  have hd (x : Space3) :
      partialD (fun y => f y ^ 4) i x * x i = 4 * radialTerm f i x := by
    rw [partialD_test_pow, radialTerm]
    norm_num
    ring
  have hb : Integrable (fun x : Space3 => f x ^ 4 * x i) := by
    have h := integrable_temperate_mul ((coord_temperate i).mul (f.hasTemperateGrowth.pow 3)) f
    convert h using 1
    funext x
    simp only [Pi.mul_apply, Pi.pow_apply]
    ring
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun x => f x ^ 4) (g := fun x : Space3 => x i) (v := axis i)
    (by simpa only [fderiv_axis, hd] using (integrable_radialTerm f i).const_mul 4)
    (by simpa only [fderiv_axis, partialD_coord, mul_one] using integrable_quartic f)
    hb (fun x _ => (f.differentiableAt (x := x)).pow 4)
    (fun x _ => (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt)
  simp only [fderiv_axis, partialD_coord, mul_one, hd, integral_const_mul] at h
  linarith

private theorem integrationByParts (f : Test) (i : Axis) :
    (∫ x, f x ^ 3 * (bracketSq x * partialD (partialD f i) i x)) =
      - (3 * (∫ x, energyTerm f i x) + 2 * ∫ x, radialTerm f i x) := by
  have h := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left
    (μ := volume) (weighted (testCube f)) (testD i f) (axis i)
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_axis, testD_apply] at h
  have hd (x : Space3) :
      partialD (weighted (testCube f)) i x * partialD f i x =
        3 * energyTerm f i x + 2 * radialTerm f i x := by
    rw [show ⇑(weighted (testCube f)) = fun y => bracketSq y * f y ^ 3 from
      funext fun y => by rw [weighted_apply, testCube_apply]]
    rw [partialD_mul (f := bracketSq) (g := fun y => f y ^ 3) (bracketSq_temperate.1.differentiable (by simp) x)
      (f.differentiableAt.pow 3), partialD_bracketSq, partialD_test_pow, energyTerm, radialTerm]
    norm_num
    ring
  simp_rw [weighted_apply, testCube_apply, hd,
    integral_add ((integrable_energyTerm f i).const_mul 3)
      ((integrable_radialTerm f i).const_mul 2), integral_const_mul] at h
  convert h using 2
  funext x
  ring

-- Complete the square one coordinate at a time, then sum over the coordinates.
private theorem pointwise_energy_lower (f : Test) (x : Space3) :
    -(3 / 2 : ℝ) * (∑ i, radialTerm f i x) ≤
      (∑ i, energyTerm f i x) + (9 / 16 : ℝ) * f x ^ 4 := by
  have hsq (i : Axis) :
      0 ≤ energyTerm f i x + (3 / 2 : ℝ) * radialTerm f i x +
        (x i ^ 2 / bracketSq x) * ((9 / 16 : ℝ) * f x ^ 4) := by
    have heq : energyTerm f i x + (3 / 2 : ℝ) * radialTerm f i x +
        (x i ^ 2 / bracketSq x) * ((9 / 16 : ℝ) * f x ^ 4) =
        (bracketSq x * f x * partialD f i x + (3 / 4 : ℝ) * x i * f x ^ 2) ^ 2 /
          bracketSq x := by
      unfold energyTerm radialTerm
      field_simp [(bracketSq_pos x).ne']
      ring
    rw [heq]
    exact div_nonneg (sq_nonneg _) (bracketSq_pos x).le
  have hs := Finset.sum_nonneg (fun (i : Axis) _ => hsq i) (s := Finset.univ)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    ← Finset.sum_div, ← EuclideanSpace.real_norm_sq_eq] at hs
  have hr : ‖x‖ ^ 2 / bracketSq x ≤ 1 := by
    rw [div_le_iff₀ (bracketSq_pos x), one_mul, bracketSq]
    linarith
  linarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ (9 / 16 : ℝ) * f x ^ 4 by positivity)]

private theorem energy_integral_lower (f : Test) :
    (9 / 16 : ℝ) * (∫ x, f x ^ 4) ≤ ∑ i, ∫ x, energyTerm f i x := by
  have hr := integrable_finsetSum Finset.univ (fun i _ => integrable_radialTerm f i)
  have he := integrable_finsetSum Finset.univ (fun i _ => integrable_energyTerm f i)
  have hp := (integrable_quartic f).const_mul (9 / 16)
  have hl := integral_mono (hr.const_mul (-(3 / 2))) (he.add hp)
    (pointwise_energy_lower f)
  simp only [Pi.add_apply, integral_add he hp, integral_const_mul,
    integral_finsetSum Finset.univ (fun i _ => integrable_radialTerm f i),
    integral_finsetSum Finset.univ (fun i _ => integrable_energyTerm f i),
    radialTerm_integral, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hl
  linarith

private def weightedLap (f : Test) : Test :=
  weighted (∑ i, testD i (testD i f))

private theorem weightedLap_apply (f : Test) (x : Space3) :
    weightedLap f x = bracketSq x * grad2 f x := by
  simp only [weightedLap, weighted_apply, sum_apply, testD_apply, grad2]

private theorem coercive_integral (f : Test) :
    (3 / 16 : ℝ) * (∫ x, f x ^ 4) ≤ -(∫ x, f x ^ 3 * weightedLap f x) := by
  have hi (i : Axis) :
      Integrable (fun x => f x ^ 3 * (bracketSq x * partialD (partialD f i) i x)) := by
    have h := integrable_temperate_mul ((f.hasTemperateGrowth.pow 3).mul bracketSq_temperate)
      (testD i (testD i f))
    simpa only [Pi.mul_apply, Pi.pow_apply, testD_apply, mul_assoc] using h
  simp_rw [weightedLap_apply, grad2, Finset.mul_sum, integral_finsetSum _ (fun i _ => hi i),
    integrationByParts, Finset.sum_neg_distrib, neg_neg, Finset.sum_add_distrib, ← Finset.mul_sum,
    radialTerm_integral, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [energy_integral_lower f]

theorem norm_rpow_four (t : ℝ) : ‖t‖ ^ (4 : ℝ) = t ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs]
  exact (by decide : Even 4).pow_abs t

theorem l4_eq (f : Test) :
    (eLpNorm f 4 volume).toReal = (∫ x, f x ^ 4) ^ (1 / 4 : ℝ) := by
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    f.continuous.aestronglyMeasurable]
  rw [show (4 : ℝ≥0∞).toReal = (4 : ℝ) by norm_num]
  simp_rw [norm_rpow_four, one_div]

private theorem holder_cubic (f g : Test) :
    -(∫ x, f x ^ 3 * g x) ≤
      (eLpNorm f 4 volume).toReal ^ 3 * (eLpNorm g 4 volume).toReal := by
  have hgi : MemLp (⇑g) (ENNReal.ofReal 4) volume := g.memLp _ _
  have hfi : MemLp (⇑(testCube f)) (ENNReal.ofReal (4 / 3)) volume := (testCube f).memLp _ _
  have hpair : (4 / 3 : ℝ).HolderConjugate 4 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := integral_mul_norm_le_Lp_mul_Lq hpair hfi hgi
  have hpow (x : Space3) : ‖testCube f x‖ ^ (4 / 3 : ℝ) = f x ^ 4 := by
    rw [testCube_apply, norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      show ((3 : ℕ) : ℝ) * (4 / 3) = 4 by norm_num, norm_rpow_four]
  simp_rw [hpow, norm_rpow_four] at h
  have hnonneg : 0 ≤ ∫ x, f x ^ 4 := integral_nonneg (fun x => by positivity)
  rw [l4_eq f, l4_eq g, ← Real.rpow_mul_natCast hnonneg,
    show (1 / 4 : ℝ) * ((3 : ℕ) : ℝ) = 1 / (4 / 3) by norm_num]
  refine le_trans ?_ h
  have hnorm : Integrable (fun x => ‖testCube f x‖ * ‖g x‖) := by
    simpa only [norm_mul] using
      (integrable_temperate_mul (testCube f).hasTemperateGrowth g).norm
  rw [← integral_neg]
  have hi : Integrable (fun x => f x ^ 3 * g x) := by
    simpa only [testCube_apply] using integrable_temperate_mul (testCube f).hasTemperateGrowth g
  apply integral_mono hi.neg hnorm
  intro x
  change -(f x ^ 3 * g x) ≤ ‖testCube f x‖ * ‖g x‖
  rw [← norm_mul, testCube_apply, Real.norm_eq_abs]
  exact neg_le_abs _

/-- The weighted Laplacian controls the unweighted L⁴ norm on real Schwartz data. -/
theorem hardyL4 (f : Test) :
    (eLpNorm f 4 volume).toReal ≤
      (16 / 3 : ℝ) * (eLpNorm (fun x => (1 + ‖x‖ ^ 2) * grad2 f x) 4 volume).toReal := by
  have h := (coercive_integral f).trans (holder_cubic f (weightedLap f))
  set A := (eLpNorm f 4 volume).toReal
  set B := (eLpNorm (weightedLap f) 4 volume).toReal
  have hA : A ^ 4 = ∫ x, f x ^ 4 := by
    change (eLpNorm f 4 volume).toReal ^ 4 = _
    rw [l4_eq, ← Real.rpow_mul_natCast (integral_nonneg (fun x => by positivity))]
    norm_num
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  rw [← hA] at h
  change A ≤ (16 / 3 : ℝ) * (eLpNorm (fun x => bracketSq x * grad2 f x) 4 volume).toReal
  simp_rw [← weightedLap_apply]
  change A ≤ (16 / 3 : ℝ) * B
  by_cases hz : A = 0
  · rw [hz]
    positivity
  · have hp : 0 < A := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
    apply (mul_le_mul_iff_right₀ (pow_pos hp 3)).mp
    nlinarith only [h]

end QG.Geometry
