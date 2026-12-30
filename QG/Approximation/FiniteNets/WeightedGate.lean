import QG.Approximation.FiniteNets.GateBounds
import QG.Approximation.FiniteNets.RingWindow

/-! Pay for the error on the annulus at fixed bounded weight. On its complement only the tail of the original label contributes. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Boson.Labels QG.Boson.LabelBounds

variable {n p : ℕ} {x y : Slice} {M : ℝ}

def ringSpace (n : ℕ) : Submodule ℝ Slice where
  carrier := {x | inRing n x}
  zero_mem' := fun i _ _ => by simp
  add_mem' := fun {x y} hx hy i k h => by rw [map_add,add_apply,hx _ _ h,hy _ _ h,add_zero]
  smul_mem' := fun a x hx i k h => by rw [map_smul,smul_apply,hx _ _ h,smul_zero]

theorem inRing.unchanged {u : MomentumLp} (hx : inRing n x) (i : Component)
    {f : Space3 → ℂ} (he : (u : Space3 → ℂ) =ᵐ[volume] fun k => f k * spectrum i x k) :
    restrictShell n u = u := by
  apply Lp.ext
  filter_upwards [restrictShell_ae n u,he] with k ha hb
  rw [ha]
  by_cases hk : k ∈ openRing n
  · rw [indicator_of_mem hk]
  rw [indicator_of_notMem hk,hb,hx _ _ hk,mul_zero]

theorem inRing.plain_fixed (hx : inRing n x) :
    gate n (plain x) = plain x :=
  funext fun i => hx.unchanged (f := 1) i (by simpa using plain_ae x i)

theorem inRing.row_fixed (hx : inRing n x) (p : ℕ) :
    gate n (row p x) = row p x :=
  funext fun i => hx.unchanged i (row_ae p x i)

theorem weighted_gate (hM : 0 < M) (h : ∀ k ∈ openRing n, gain p k ≤ M) (x : Slice) :
    ‖gate n (row p x)‖ ≤ M * ‖gate n (plain x)‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm (gate n (plain x)) i) hM.le)
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [restrictShell_ae n (row p x i),restrictShell_ae n (plain x i),
    row_ae p x i,plain_ae x i] with k ha hb hc hd
  unfold gate
  rw [ha,hb]
  by_cases hk : k ∈ openRing n
  · rw [indicator_of_mem hk,indicator_of_mem hk,hc,hd,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans (gain_ge ..))]
    exact mul_le_mul_of_nonneg_right (h k hk) (norm_nonneg _)
  rw [indicator_of_notMem hk,indicator_of_notMem hk,norm_zero,mul_zero]

theorem row_estimate (hM : 0 < M) (h : ∀ k ∈ openRing n, gain p k ≤ M) (hy : inRing n y) :
    ‖row p (x-y)‖ ≤ ‖row p x - gate n (row p x)‖ + M * ‖gate n (plain (x-y))‖ := by
  have he : row p (x-y) = (row p x - gate n (row p x)) + gate n (row p (x-y)) := by
    rw [map_sub,gate_sub,hy.row_fixed,sub_add_sub_cancel]
  conv_lhs => rw [he]
  exact (norm_add_le ..).trans (add_le_add le_rfl (weighted_gate hM h _))

theorem inRing.pair (hx : inRing n x) (y : Slice) :
    ⟪inL2 x,inL2 y⟫_ℝ ≤ 10 * ‖inL2 x‖ * ‖gate n (plain y)‖ := by
  have h (i : Component) : ⟪plain x i,plain y i⟫_ℂ = ⟪plain x i,gate n (plain y) i⟫_ℂ := by
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [restrictShell_ae n (plain y i),plain_ae x i] with k ha hb
    unfold gate
    rw [ha]
    by_cases hk : k ∈ openRing n
    · rw [indicator_of_mem hk]
    rw [hb,hx _ _ hk,inner_zero_left,inner_zero_left]
  rw [freqPair]
  simp_rw [h]
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (f := fun i => (⟪plain x i,gate n (plain y) i⟫_ℂ).re)
    (g := fun _ => ‖inL2 x‖ * ‖gate n (plain y)‖)
    (fun i _ => (Complex.re_le_norm _).trans ((norm_inner_le_norm ..).trans
      (mul_le_mul (plain_entry x i) (norm_le_pi_norm _ i) (norm_nonneg _) (norm_nonneg _))))
  refine hh.trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ,show Fintype.card Component = 10 by decide,
    nsmul_eq_mul,mul_assoc,Nat.cast_ofNat]

end QG.Approximation
