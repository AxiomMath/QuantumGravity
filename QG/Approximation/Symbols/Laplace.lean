import QG.Approximation.Symbols.Angular
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-! A Banach-valued atomic Laplace series on an open patch. Differentiate inside the closed span and use powers of a quadratic to isolate one frequency even when the atoms accumulate. -/

noncomputable section
open Set Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {w : ι → ℝ} {v u : ι → E} {r : ℝ} {s : Set ℝ} {M : Submodule ℝ E}

def laplace (w : ι → ℝ) (v : ι → E) (x : ℝ) := ∑' i, Real.exp (w i * x) • v i

omit [CompleteSpace E] in
theorem laplace_bound (hw : ∀ i, w i ∈ Icc 0 r) (hv : Summable fun i => ‖v i‖)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    Summable fun i => ‖Real.exp (w i * x) • v i‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_)
    (hv.mul_left (Real.exp r))
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    ((mul_le_of_le_one_right (hw i).1 hx.2).trans (hw i).2)) (norm_nonneg _)

theorem laplace_deriv (hw : ∀ i, w i ∈ Icc 0 r) (hv : Summable fun i => ‖v i‖)
    {x : ℝ} (hx : x ∈ Ioo 0 1) :
    HasDerivAt (laplace w v) (laplace w (fun i => w i • v i) x) x := by
  refine hasDerivAt_tsum_of_isPreconnected (g := fun i t => Real.exp (w i * t) • v i)
    (g' := fun i t => Real.exp (w i * t) • w i • v i)
    (hv.mul_left (Real.exp r * r)) isOpen_Ioo isPreconnected_Ioo ?_ ?_
      hx (laplace_bound hw hv (Ioo_subset_Icc_self hx)).of_norm hx
  · intro i y _
    simpa only [mul_one,mul_smul] using
      (((hasDerivAt_id' y).const_mul (w i)).exp.smul_const (v i))
  intro i y hy
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (hw i).1,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (Real.exp_le_exp.mpr
      ((mul_le_of_le_one_right (hw i).1 hy.2.le).trans (hw i).2)) (hw i).2
        (hw i).1 (Real.exp_pos _).le) (norm_nonneg _)

structure LaplaceIn (M : Submodule ℝ E) (s : Set ℝ) (w : ι → ℝ) (v : ι → E) : Prop where
  norm : Summable fun i => ‖v i‖
  mem : ∀ x ∈ s, laplace w v x ∈ M

namespace LaplaceIn

omit [CompleteSpace E] in
theorem smul (h : LaplaceIn M s w v) (a : ℝ) :
    LaplaceIn M s w (fun i => a • v i) := by
  refine ⟨by simp_rw [norm_smul]; exact h.norm.mul_left _,fun x hx => ?_⟩
  simp_rw [laplace,smul_comm _ a,tsum_const_smul'']
  exact M.smul_mem _ (h.mem x hx)

variable (hw : ∀ i, w i ∈ Icc 0 r) (hs : s ⊆ Ioo 0 1)
include hw hs

theorem sub (h : LaplaceIn M s w v) (hu : LaplaceIn M s w u) :
    LaplaceIn M s w (fun i => v i - u i) := by
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
    (h.norm.add hu.norm),fun x hx => ?_⟩
  have he := Ioo_subset_Icc_self (hs hx)
  simp_rw [laplace,smul_sub]
  rw [Summable.tsum_sub (laplace_bound hw h.norm he).of_norm (laplace_bound hw hu.norm he).of_norm]
  exact M.sub_mem (h.mem x hx) (hu.mem x hx)

variable (ho : IsOpen s) (hc : IsClosed (M : Set E))
include ho hc

theorem derivative (h : LaplaceIn M s w v) :
    LaplaceIn M s w (fun i => w i • v i) := by
  constructor
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) (h.norm.mul_left r)
    rw [norm_smul,Real.norm_of_nonneg (hw i).1]
    exact mul_le_mul_of_nonneg_right (hw i).2 (norm_nonneg _)
  intro x hx
  apply hc.mem_of_tendsto (laplace_deriv hw h.norm (hs hx)).tendsto_slope
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)] with y hy
  rw [slope_def_module]
  exact M.smul_mem _ (M.sub_mem (h.mem y hy) (h.mem x hx))

theorem shift (h : LaplaceIn M s w v) (a : ℝ) :
    LaplaceIn M s w (fun i => (w i - a) • v i) := by
  simp_rw [sub_smul]
  exact (h.derivative hw hs ho hc).sub hw hs (h.smul a)

def peak (w : ι → ℝ) (r : ℝ) (j i : ι) := 1 - (r⁻¹ * (w i - w j))^2

theorem peak_powers (h : LaplaceIn M s w v) (j : ι) (n : ℕ) :
    LaplaceIn M s w (fun i => peak w r j i ^ n • v i) := by
  induction n with
  | zero => simpa only [pow_zero,one_smul]
  | succ n ih =>
    have ht := (ih.shift hw hs ho hc (w j)).shift hw hs ho hc (w j)
    have he := ih.sub hw hs (ht.smul (r⁻¹^2))
    simp_rw [pow_succ' (peak w r _ _) n, mul_smul, peak, sub_smul, one_smul, mul_pow,
      pow_two (w _ - w _), mul_smul]
    simpa only [peak,mul_pow,pow_two (w _ - w _)] using he

omit hs ho hc in
theorem peak_range (hr : 0 < r) (j i : ι) : peak w r j i ∈ Icc 0 1 := by
  have hl : |r⁻¹ * (w i - w j)| ≤ 1 := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr,mul_one,abs_le]
    constructor <;> linarith [(hw i).1,(hw i).2,(hw j).1,(hw j).2]
  have hb := pow_le_one₀ (abs_nonneg _) hl (n := 2)
  rw [sq_abs] at hb
  exact ⟨sub_nonneg.mpr hb,sub_le_self _ (sq_nonneg _)⟩

theorem atom (h : LaplaceIn M s w v) (hr : 0 < r) (hne : s.Nonempty) (j : ι)
    (he : ∀ i, w i = w j → v i = v j) : v j ∈ M := by
  by_cases hz : v j = 0
  · rw [hz]; exact M.zero_mem
  obtain ⟨x,hx⟩ := hne
  let b (i : ι) : ℝ := if w i = w j then Real.exp (w i * x) else 0
  have hn (i : ι) : 0 ≤ b i := by unfold b; split <;> positivity
  have hsum := laplace_bound hw h.norm (Ioo_subset_Icc_self (hs hx))
  have hb : Summable b := by
    apply Summable.of_nonneg_of_le hn _ (hsum.div_const ‖v j‖)
    intro i
    rw [le_div_iff₀ (norm_pos_iff.mpr hz)]
    unfold b
    split
    · rename_i h'
      rw [he i h',norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [zero_mul]
    exact norm_nonneg _
  have hpos : 0 < ∑' i, b i :=
    lt_of_lt_of_le (show 0 < b j by simpa [b] using Real.exp_pos (w j * x)) (hb.le_tsum j (fun i _ => hn i))
  have ht : Tendsto (fun n : ℕ => laplace w (fun i => peak w r j i ^ n • v i) x)
      atTop (𝓝 ((∑' i, b i) • v j)) := by
    rw [← hb.tsum_smul_const]
    refine tendsto_tsum_of_dominated_convergence hsum (fun i => ?_) ?_
    · by_cases hi : w i = w j
      · simp [b,peak,hi,he i hi]
      have hlt : peak w r j i < 1 := sub_lt_self _
        (sq_pos_of_ne_zero (mul_ne_zero (inv_ne_zero hr.ne') (sub_ne_zero.mpr hi)))
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (peak_range hw hr j i).1 hlt
      simpa only [b,ite_eq_right hi,zero_smul,smul_zero] using
        (tendsto_const_nhds (x := Real.exp (w i * x))).smul (ht.smul_const (v i))
    exact .of_forall fun n i => by
      rw [smul_comm, norm_smul, Real.norm_of_nonneg
        (pow_nonneg (peak_range hw hr j i).1 n)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀
        (peak_range hw hr j i).1 (peak_range hw hr j i).2)
  have hm : (∑' i, b i) • v j ∈ M := hc.mem_of_tendsto ht
    (.of_forall fun n => (h.peak_powers hw hs ho hc j n).mem x hx)
  simpa only [inv_smul_smul₀ hpos.ne'] using M.smul_mem (∑' i, b i)⁻¹ hm

end LaplaceIn
end QG.Approximation
