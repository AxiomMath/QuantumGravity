import QG.Scalar.Geometry.Dirichlet.InverseStability
import QG.Geometry.Constraints.Boundary
import QG.Geometry.Constraints.Variations
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Homogeneous Sobolev control of the compact auxiliary tests. -/

noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry

set_option synthInstance.maxSize 1024

private theorem norm_fderiv_le_sum (f : Function3) (x : Space3) :
    ‖fderiv ℝ f x‖ ≤ ∑ i, ‖partialD f i x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro w
  calc
    ‖fderiv ℝ f x w‖ = ‖∑ i, w i * partialD f i x‖ := by
      conv_lhs => rw [← axis_sum w, map_sum]
      simp only [map_smul, smul_eq_mul, partialD]
    _ ≤ ∑ i, ‖w i * partialD f i x‖ := norm_sum_le _ _
    _ ≤ (∑ i, ‖partialD f i x‖) * ‖w‖ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w i) (norm_nonneg _)

theorem compact_partialD_memLp {f : Function3} (hf : ContDiff ℝ 1 f)
    (hk : HasCompactSupport f) (p : ℝ≥0∞) (i : Axis) : MemLp (partialD f i) p volume :=
  (partialD_continuous hf i).memLp_of_hasCompactSupport (hk.fderiv_apply ℝ (axis i))

private theorem lpNorm_fderiv_le_sum {f : Function3} (hf : ContDiff ℝ 1 f)
    (hk : HasCompactSupport f) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    lpNorm (fderiv ℝ f) p volume ≤ ∑ i, lpNorm (partialD f i) p volume := by
  let g (i : Axis) : Function3 := fun x => ‖partialD f i x‖
  have hg (i : Axis) : MemLp (g i) p volume := (compact_partialD_memLp hf hk p i).norm
  have hsum : MemLp (∑ i, g i) p volume := memLp_finsetSum' _ fun i _ => hg i
  refine (lpNorm_mono_real hsum ?_).trans ?_
  · intro x
    simp only [g]
    exact norm_fderiv_le_sum f x
  · have h := lpNorm_sum_le (s := Finset.univ) (fun i _ => hg i) hp
    refine h.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    exact lpNorm_norm (compact_partialD_memLp hf hk p i).aestronglyMeasurable p

/-- A Sobolev constant for the three-dimensional homogeneous gradient norm. -/
def compactSobolevConstant : ℝ :=
  (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Space3) 2 : ℝ)

theorem compactSobolevConstant_nonneg : 0 ≤ compactSobolevConstant := NNReal.coe_nonneg _

/-- The L⁶ norm of a compact scalar test is controlled by the sum of its
three L² directional derivative norms. -/
theorem compact_sobolev {f : Function3} (hf : ContDiff ℝ 1 f) (hk : HasCompactSupport f) :
    lpNorm f 6 volume ≤ compactSobolevConstant * ∑ i, lpNorm (partialD f i) 2 volume := by
  have hn : Module.finrank ℝ Space3 = 3 := by norm_num [Space3]
  have he := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure Space3) hf hk
    (p := 2) (p' := 6) (by norm_num) (by simp [hn]) (by norm_num [hn])
  have hg : MemLp (fderiv ℝ f) 2 volume :=
    (hf.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport (hk.fderiv ℝ)
  have hfin : (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Space3) 2 : ℝ≥0∞) *
      eLpNorm (fderiv ℝ f) 2 volume ≠ ∞ := ENNReal.mul_ne_top (by simp) hg.eLpNorm_ne_top
  have h := ENNReal.toReal_mono hfin he
  have hs : lpNorm f 6 volume ≤ compactSobolevConstant * lpNorm (fderiv ℝ f) 2 volume := by
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eLpNorm, ENNReal.coe_ofNat,
      compactSobolevConstant] using h
  exact hs.trans (mul_le_mul_of_nonneg_left (lpNorm_fderiv_le_sum hf hk 2 (by norm_num))
    compactSobolevConstant_nonneg)

theorem lpNorm_two_sq {f : Function3} (hf : AEStronglyMeasurable f volume) :
    (lpNorm f 2 volume)^2 = ∫ x, (f x)^2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  exact integral_nonneg fun _ => sq_nonneg _

theorem auxField_partialD_le_dirichlet {a : Aux} (ha : QG.ScalarModel.variation a)
    {f : Function3} (hf : f ∈ auxFields a) (i : Axis) :
    lpNorm (partialD f i) 2 volume ≤ dirichlet a := by
  have hg := compact_partialD_memLp ((ha f hf).2 1) (ha f hf).1 2 i
  have hnonneg (g : Function3) : 0 ≤ ∑ j, ∫ x, (partialD g j x)^2 :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun x => sq_nonneg _
  let q (g : Function3) := ∑ j, ∫ x, (partialD g j x)^2
  have hlist : ∀ z ∈ (auxFields a).map q, 0 ≤ z := by
    intro z hz
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hz
    exact hnonneg g
  unfold dirichlet
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [lpNorm_two_sq hg.aestronglyMeasurable, Real.sq_sqrt (List.sum_nonneg hlist)]
  refine (Finset.single_le_sum (f := fun j => ∫ x, (partialD f j x)^2)
    (fun j _ => integral_nonneg fun x => sq_nonneg (partialD f j x))
    (Finset.mem_univ i)).trans ?_
  exact List.single_le_sum hlist (q f) (List.mem_map_of_mem hf)

/-- Each of the eight scalar slots of any compact smooth auxiliary
variation belongs to L⁶ and is controlled by its full Dirichlet norm. -/
theorem auxField_sobolev {a : Aux} (ha : QG.ScalarModel.variation a)
    {f : Function3} (hf : f ∈ auxFields a) :
    MemLp f 6 volume ∧ lpNorm f 6 volume ≤ (3 * compactSobolevConstant) * dirichlet a := by
  have h := (ha f hf).2 1
  have hk := (ha f hf).1
  refine ⟨h.continuous.memLp_of_hasCompactSupport hk, (compact_sobolev h hk).trans ?_⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    auxField_partialD_le_dirichlet ha hf i
  have h1 : (∑ i : Axis, lpNorm (partialD f i) 2 volume) ≤ 3 * dirichlet a := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      using hsum
  calc
    _ ≤ compactSobolevConstant * (3 * dirichlet a) :=
      mul_le_mul_of_nonneg_left h1 compactSobolevConstant_nonneg
    _ = _ := by ring

end QG.Scalar.Geometry
