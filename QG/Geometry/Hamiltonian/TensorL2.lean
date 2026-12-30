import QG.Geometry.Constraints.TTDensity
import QG.Approximation.Symbols.Flat
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! The spatial L² projection for the scalar force. The two tensor
indices both enter the Hilbert norm. The weak divergence is the
distributional pairing against derivatives of scalar test functions. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace ENNReal Topology
namespace QG.Geometry
open ScalarModel Approximation

abbrev TensorL2 := PiLp 2 (fun _ : Axis × Axis => RealL2)

def scalarL2 : Test →L[ℝ] RealL2 := SchwartzMap.toLpCLM ℝ ℝ 2 volume

def tensorL2 : TensorTest →L[ℝ] TensorL2 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis × Axis => RealL2)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i =>
      scalarL2 ∘L ContinuousLinearMap.proj i.2 ∘L ContinuousLinearMap.proj i.1

theorem tensorL2_apply (q : TensorTest) (i j : Axis) :
    tensorL2 q (i,j) = scalarL2 (q i j) := rfl

theorem tensorL2_inner (q p : TensorTest) :
    ⟪tensorL2 q, tensorL2 p⟫_ℝ = ∫ x, ∑ i, ∑ j, q i j x * p i j x := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp_rw [tensorL2_apply]
  have hi (i j : Axis) : Integrable (fun x => q i j x * p i j x) :=
    ((q i j).memLp 2 volume).integrable_mul ((p i j).memLp 2 volume)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ => inner_test (q i j) (p i j)

theorem testL2_ibp (f g : Test) (i : Axis) :
    ⟪scalarL2 f, scalarL2 (testD i g)⟫_ℝ = -⟪scalarL2 (testD i f), scalarL2 g⟫_ℝ := by
  change ⟪f.toLp 2 volume, (testD i g).toLp 2 volume⟫_ℝ =
    -⟪(testD i f).toLp 2 volume, g.toLp 2 volume⟫_ℝ
  rw [inner_test, inner_test]
  exact SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left f g (axis i)

structure WeakTT (u : TensorL2) : Prop where
  symm (i j : Axis) : u (i,j) = u (j,i)
  trace : ∑ i, u (i,i) = 0
  div (j : Axis) (f : Test) : ∑ i, ⟪u (i,j), scalarL2 (testD i f)⟫_ℝ = 0

def spatialTT : Submodule ℝ TensorL2 where
  carrier := {u | WeakTT u}
  zero_mem' := by constructor <;> simp
  add_mem' {u v} hu hv := by
    change WeakTT u at hu
    change WeakTT v at hv
    constructor
    · intro i j
      simp only [PiLp.add_apply, hu.symm i j, hv.symm i j]
    · simp only [PiLp.add_apply, Finset.sum_add_distrib, hu.trace, hv.trace, add_zero]
    · intro j f
      simp only [PiLp.add_apply, inner_add_left, Finset.sum_add_distrib, hu.div, hv.div, add_zero]
  smul_mem' a u hu := by
    change WeakTT u at hu
    constructor
    · intro i j
      simp only [PiLp.smul_apply, hu.symm i j]
    · simp only [PiLp.smul_apply, ← Finset.smul_sum, hu.trace, smul_zero]
    · intro j f
      simp only [PiLp.smul_apply, real_inner_smul_left, ← Finset.mul_sum, hu.div, mul_zero]

theorem spatialTT_closed : IsClosed (spatialTT : Set TensorL2) := by
  have hc (i j : Axis) : Continuous (fun v : TensorL2 => v (i,j)) :=
    PiLp.continuous_apply _ _ _
  have he : (spatialTT : Set TensorL2) =
      (⋂ i, ⋂ j, {u : TensorL2 | u (i,j) = u (j,i)}) ∩
      {u | ∑ i, u (i,i) = 0} ∩
      ⋂ j, ⋂ f : Test, {u | ∑ i, ⟪u (i,j), scalarL2 (testD i f)⟫_ℝ = 0} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨⟨h.symm, h.trace⟩, h.div⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [he]
  exact ((isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (hc i j) (hc j i)).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ => hc i i) continuous_const)).inter
      (isClosed_iInter fun j => isClosed_iInter fun f =>
        isClosed_eq (continuous_finsetSum _ fun i _ => (hc i j).inner continuous_const)
          continuous_const)

instance spatialTT_complete : CompleteSpace spatialTT := spatialTT_closed.completeSpace_coe

theorem tensorL2_mem (q : TT) : tensorL2 q.val ∈ spatialTT := by
  constructor
  · intro i j
    rw [tensorL2_apply, tensorL2_apply, (tt_spec q).1]
  · simp only [tensorL2_apply, ← map_sum, tt_trace, map_zero]
  · intro j f
    simp only [tensorL2_apply, testL2_ibp, Finset.sum_neg_distrib, ← sum_inner, ← map_sum,
      tt_div, map_zero, inner_zero_left, neg_zero]

private theorem weight_mem_four : MemLp (weight 8) 4 volume := by
  have hm : AEStronglyMeasurable (weight 8) volume :=
    (weightBCF 8).continuous.aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hm (by norm_num) (by norm_num)]
  have h (x : Space3) : ‖weight 8 x‖ ^ (4 : ℝ≥0∞).toReal = weight (8*4) x := by
    rw [Real.norm_of_nonneg (weight_pos _ _).le, weight_mul,
      show (4 : ℝ≥0∞).toReal = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  simp_rw [h]
  exact weight_integrable (by decide)

theorem dense_bilap_L2 : DenseRange (fun f : Test => scalarL2 (testLap (testLap f))) := by
  have : ENNReal.HolderTriple 4 4 2 := holder_four
  let M := ContinuousLinearMap.mul ℝ ℝ
  let w := weight_mem_four.toLp (weight 8)
  let a : Orders 0 := ⟨0, Fin.elim0⟩
  let F (u : Sob 0 2) : RealL2 := M.holderL volume 4 4 2 w (u.val a)
  have hc : Continuous F :=
    (M.holderL volume 4 4 2 w).continuous.comp ((continuous_apply a).comp continuous_subtype_val)
  have he (f : Test) : F (includeTest 0 2 f) = scalarL2 f := by
    apply Lp.ext
    change ⇑(M.holder 2 w (weightedL4 2 f)) =ᵐ[volume] ⇑(f.toLp 2 volume)
    filter_upwards [M.coeFn_holder (r := 2) w (weightedL4 2 f), weight_mem_four.coeFn_toLp,
      weightedL4_ae 2 f, f.coeFn_toLp 2 volume] with x hx hw hf hf'
    rw [hx, hf, hf']
    change weight_mem_four.toLp (weight 8) x * (bracket x ^ 2 * f x) = f x
    rw [hw, ← mul_assoc, bracket_sq, weight,
      show -((↑(8:ℕ) : ℝ) / 4) / 2 = -1 by norm_num, Real.rpow_neg_one,
      inv_mul_cancel₀ (by positivity), one_mul]
  have hd : DenseRange F := by
    apply DenseRange.of_comp (g := includeTest 0 2)
    rw [show F ∘ includeTest 0 2 = scalarL2 from funext he]
    exact SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top
  simpa only [Function.comp_def, he] using hd.comp (dense_bilap 0 (le_refl 2)) hc

end QG.Geometry
