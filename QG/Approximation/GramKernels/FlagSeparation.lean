import QG.Approximation.GramKernels.EscapingAxis

/-! Distinct scalar shifts have vanishing overlap. Equal shifts leave unit overlap with exactly zero phase. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel

variable {α : Type} {l : Filter α} {U : Ultrafilter α} {K : Set Label}
    {h : ℝ} {f : α → Test} {n : α → ℕ} {z : α → Label}

def sep (p q : FlagPoint) := (p.1-q.1)^2 + (p.2-q.2)^2

theorem sep_pos {p q : FlagPoint} (hp : p ≠ q) : 0 < sep p q := by
  by_cases hx : p.1 = q.1
  · have hy : p.2 ≠ q.2 := fun h => hp (Prod.ext hx h)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (sq_nonneg _)

theorem shared_same (G : FormPair) (x : Label) : shared G x x = 1 := by
  rw [shared,← two_mul,sub_self,Complex.exp_zero]

theorem shared_norm (h : ℝ) (p q : FlagPoint) (u : Test) :
    ‖shared (fullForm h) (flag u p) (flag u q)‖ =
      Real.exp (flat (scalarSlot u) (scalarSlot u) * (-temp h * sep p q)) := by
  rw [shared,Complex.norm_exp]
  congr 1
  simp only [fullForm_eq,flag,sigma,flat_eq_inner,map_smul,real_inner_smul_left,
    real_inner_smul_right,sep]
  simp [pow_two]
  ring

theorem Escape.sep_limit (e : Escape K) (hh : 0 < h) (p q : FlagPoint) :
    Tendsto (fun r : ℕ => shared (fullForm h) (flag (e.field r) p) (flag (e.field r) q))
      atTop (𝓝 (if p = q then 1 else 0)) := by
  split
  · subst q
    simp [shared_same]
  rename_i hp
  have ht := temp_pos hh
  have hs := sep_pos hp
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [shared_norm,e.height]
  have ha : Tendsto (fun r : ℕ => (r:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
  exact Real.tendsto_exp_atBot.comp (ha.atTop_mul_const_of_neg (by
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos ht) hs))

end QG.Approximation
