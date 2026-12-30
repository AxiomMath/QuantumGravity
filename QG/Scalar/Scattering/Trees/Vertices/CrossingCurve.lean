import QG.Scalar.Scattering.Trees.Vertices.Five
import QG.Scalar.Scattering.SoftLimits.Packets.HardTest
import Mathlib.Analysis.Analytic.Constructions

/-! A polynomial deformation of the recoil configuration. At b = 1 the
incoming particles are both scalar. On (-1,0) the second scalar and
the first outgoing tensor have changed energy signs. The other two
tensors have strictly positive outgoing energy throughout. -/

noncomputable section
open Set
open scoped InnerProductSpace
namespace QG.Scalar.Scattering.Crossing
open ScalarModel
open private inner_space3 axis_norm axis_apply fiveIn_eq fiveOut_eq fiveOut_norm
  from QG.Scalar.Scattering.Trees.Vertices.Shape

def side (s b : ℝ) : Space3 :=
  (s * (1+b)) • axis 0 - ((4*b-1)/2) • axis 1 + (1-b^2) • axis 2

theorem side_norm (s b : ℝ) (hs : s^2 = 1) : ‖side s b‖ = 3/2 + b^2 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← real_inner_self_eq_norm_sq, inner_space3]
  norm_num [side, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, axis_apply]
  linear_combination (1+b)^2 * hs

def momenta (b : ℝ) : PairIndex 2 3 → Four :=
  let d := 2 * (1+b)
  let e := 3/2 + b^2
  Sum.elim ![(d, d • axis 2), (b*d, (-(b*d)) • axis 2)]
    ![-(4*b-1, (4*b-1) • axis 1), -(e, side 1 b), -(e, side (-1) b)]

theorem analytic (t : ℝ) (i : PairIndex 2 3) :
    AnalyticAt ℝ (fun b => momenta b i) t := by
  rcases i with i | i <;> fin_cases i <;> simp [momenta, side] <;> fun_prop

theorem at_recoil : momenta 1 = fiveShape 4 (3/4) := by
  have hroot : Real.sqrt (1-3/4) = 1/2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [← fiveShape_signed]
  funext i
  rcases i with i | i
  · fin_cases i <;> norm_num [momenta, signedLegs, fiveIn_eq, nullVec, norm_smul, axis_norm]
  · have hη : (3/4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num [Ioo]
    have hn := fiveOut_norm 4 (3/4) (by norm_num) hη i
    simp only [signedLegs, Sum.elim_inr, nullVec, hn]
    rw [fiveOut_eq, hroot]
    fin_cases i <;> norm_num [momenta, side, smul_sub, smul_smul]

def swap : Equiv.Perm (PairIndex 2 3) := Equiv.swap (.inl 1) (.inr 0)

def incoming (b : ℝ) : Shell 2 := ![(2*(1+b)) • axis 2, (1-4*b) • axis 1]
def outgoing (b : ℝ) : Shell 3 := ![(b*(2*(1+b))) • axis 2, side 1 b, side (-1) b]

theorem signed {b : ℝ} (hb : b ∈ Ioo (-1 : ℝ) 0) :
    momenta b ∘ swap = signedLegs (incoming b) (outgoing b) := by
  have hd : 0 < 2*(1+b) := by linarith [hb.1]
  have hy : 0 < 1-4*b := by linarith [hb.2]
  have hs : b*(2*(1+b)) < 0 := mul_neg_of_neg_of_pos hb.2 hd
  have hm : 4*b-1 = -(1-4*b) := by ring
  funext a
  rcases a with i | i
  · fin_cases i
    · change (2*(1+b), (2*(1+b)) • axis 2) = nullVec ((2*(1+b)) • axis 2)
      rw [nullVec, norm_smul, axis_norm, mul_one, Real.norm_of_nonneg hd.le]
    · change -(4*b-1, (4*b-1) • axis 1) = nullVec ((1-4*b) • axis 1)
      rw [hm, nullVec, norm_smul, axis_norm, mul_one, Real.norm_of_nonneg hy.le,
        neg_smul, Prod.neg_mk, neg_neg, neg_neg]
  · fin_cases i
    · change (b*(2*(1+b)), (-(b*(2*(1+b)))) • axis 2) = -nullVec ((b*(2*(1+b))) • axis 2)
      rw [nullVec, norm_smul, axis_norm, mul_one, Real.norm_eq_abs, abs_of_neg hs,
        neg_smul, Prod.neg_mk, neg_neg]
    · change -(3/2+b^2, side 1 b) = -nullVec (side 1 b)
      rw [nullVec, side_norm 1 b (by norm_num)]
    · change -(3/2+b^2, side (-1) b) = -nullVec (side (-1) b)
      rw [nullVec, side_norm (-1) b (by norm_num)]

theorem conserved (b : ℝ) : ∑ i, momenta b i = 0 := by
  rw [Fintype.sum_sum_type]
  apply Prod.ext
  · simp [momenta, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  · simp [momenta, side, Fin.sum_univ_two, Fin.sum_univ_three]
    module

theorem physical {b : ℝ} (hb : b ∈ Ioo (-1 : ℝ) 0) :
    massShell (incoming b) ∧ massShell (outgoing b) ∧ total (incoming b) = total (outgoing b) := by
  have htot : total (incoming b) = total (outgoing b) := by
    rw [← sub_eq_zero, ← signedLegs_sum_eq, ← signed hb]
    exact (Equiv.sum_comp swap (momenta b)).trans (conserved b)
  have hd : 0 < 2*(1+b) := by linarith [hb.1]
  have hy : 0 < 1-4*b := by linarith [hb.2]
  have hs : b*(2*(1+b)) < 0 := mul_neg_of_neg_of_pos hb.2 hd
  have h1 : 0 < 1+b := by linarith [hb.1]
  have hm : 0 < invariantMass (total (incoming b)) := by
    apply Real.sqrt_pos.mpr
    rw [minkowski, inner_space3]
    norm_num [incoming, total, nullVec, Fin.sum_univ_two, norm_smul, Real.norm_eq_abs,
      axis_norm, abs_of_pos h1, abs_of_pos hy, PiLp.add_apply, PiLp.smul_apply, axis_apply]
    nlinarith only [mul_pos hd hy]
  refine ⟨⟨fun i => norm_pos_iff.mp ?_, hm⟩,
    ⟨fun i => norm_pos_iff.mp ?_, htot ▸ hm⟩,htot⟩
  · fin_cases i <;> simp [incoming, norm_smul, axis_norm, h1.ne', hy.ne']
  · fin_cases i
    · change 0 < ‖(b*(2*(1+b))) • axis 2‖
      rw [norm_smul, axis_norm, mul_one]
      exact norm_pos_iff.mpr hs.ne
    · change 0 < ‖side 1 b‖
      rw [side_norm 1 b (by norm_num)]
      positivity
    · change 0 < ‖side (-1) b‖
      rw [side_norm (-1) b (by norm_num)]
      positivity

end QG.Scalar.Scattering.Crossing
