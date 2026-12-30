import QG.Cutoffs.Series
import QG.Cutoffs.Core

/-! Absolute convergence on each Hermite input. The extra 2^(d²)
allowed by the simple ladder bound is paid by the degree prices. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Cutoffs
open ScalarModel Oscillator

variable {H : Hilbert} {hbar : ℝ} {n d : ℕ} (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

private theorem wordCost (k : ℕ) (l : List (Variable n)) (p : CorePoly n) :
    ‖core hh U (weight hh U (halfWeight k) (polyWord hbar l p))‖ ≤
      (2 * scale hbar * (2 : ℝ)^(k+l.length))^l.length *
        ‖core hh U (weight hh U (halfWeight (k+l.length)) p)‖ := by
  have hs := scale_pos hh
  induction l generalizing k with
  | nil => simp [polyWord]
  | cons v l ih =>
    change ‖core hh U (weight hh U (halfWeight k) (polyOp hbar v (polyWord hbar l p)))‖ ≤ _
    apply (polyOp_bound hh U _ _ _).trans
    have ht := ih (k+1)
    rw [show k+1+l.length = k+(l.length+1) by omega] at ht
    conv_rhs => rw [List.length_cons, pow_succ', mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right k _)) (by positivity))
      ht (norm_nonneg _) (by positivity)

/-- Cost of any ordering on one normalized occupation. -/
theorem wordOnOccupation (m : Occupation n) (l : List (Variable n)) :
    ‖core hh U (polyWord hbar l (unitPoly hh U m))‖ ≤
      (2 * scale hbar * Real.sqrt (1 + level m) * (2 : ℝ)^l.length)^l.length := by
  have h := wordCost hh U 0 l (unitPoly hh U m)
  have h₀ : halfWeight (n := n) 0 = fun _ => 1 := by funext i; exact pow_zero _
  rw [h₀, weight_one, Module.End.one_apply, zero_add, weight_unitPoly,
    map_smul, norm_smul, Complex.norm_real, halfWeight,
    Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _),
    (unitPoly_orthonormal hh U).1 m, mul_one] at h
  rwa [← mul_pow, mul_right_comm] at h

theorem orderOnOccupation (m : Occupation n) (l : List (Variable n)) :
    ‖core hh U (polyOrder hbar l (unitPoly hh U m))‖ ≤
      (2 * scale hbar * Real.sqrt (1 + level m) * (2 : ℝ)^l.length)^l.length := by
  let C := (2 * scale hbar * Real.sqrt (1 + level m) * (2 : ℝ)^l.length)^l.length
  rw [polyOrder, LinearMap.smul_apply, map_smul, norm_smul, norm_inv,
    Complex.norm_natCast, LinearMap.sum_apply, map_sum]
  calc
    _ ≤ (l.length.factorial : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin l.length), C := by
      refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun σ _ => ?_) (by positivity)
      simpa only [List.length_ofFn] using
        wordOnOccupation hh U m (List.ofFn fun i => l[σ i])
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, inv_mul_cancel_left₀ (by exact_mod_cast Nat.factorial_ne_zero _)]

theorem layerOnOccupation (m : Occupation n) (q : SymbolPoly n)
    (h : ∀ a ∈ q, a.2.length = d) :
    ‖core hh U (polyQuant hbar q (unitPoly hh U m))‖ ≤
      coeffNorm q * (2 * scale hbar * Real.sqrt (1 + level m) * (2 : ℝ)^d)^d := by
  induction q with
  | nil => simp [polyQuant, coeffNorm]
  | cons a q ih =>
    have ha := orderOnOccupation hh U m a.2
    rw [h a (List.mem_cons_self ..)] at ha
    rw [show polyQuant hbar (a :: q) = (a.1 : ℂ) • polyOrder hbar a.2 + polyQuant hbar q from rfl,
      show coeffNorm (a :: q) = |a.1| + coeffNorm q from rfl,
      LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ (ih fun b hb => h b (List.mem_cons_of_mem a hb)))
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

namespace Expansion
variable (P : Expansion n)

theorem occupationNorm (m : Occupation n) :
    Summable fun d => ‖core hh U (polyQuant hbar (P.layer d) (unitPoly hh U m))‖ := by
  refine Summable.of_norm_bounded_eventually P.costs ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [factorialTail (2 * scale hbar * Real.sqrt (1 + level m))] with d hd
  rw [norm_norm]
  apply (layerOnOccupation hh U m (P.layer d) (P.degree d)).trans
  have hs := scale_pos hh
  rw [mul_comm (coeffNorm _)]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (by positivity) hd d).trans (le_add_of_nonneg_left zero_le_one))
    (coeffNorm_nonneg _)

theorem appliedNorm (p : CorePoly n) :
    Summable fun d => ‖core hh U (polyQuant hbar (P.layer d) p)‖ := by
  have hp : p ∈ Submodule.span ℂ (Set.range (unitPoly hh U)) := by rw [span_unitPoly]; trivial
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m,rfl⟩ := hx
    exact P.occupationNorm hh U m
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add]
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _)
      (hx.add hy)
  | smul a x _ hx =>
    simp only [map_smul, norm_smul]
    exact hx.mul_left _

theorem applied (p : CorePoly n) :
    Summable fun d => core hh U (polyQuant hbar (P.layer d) p) :=
  (P.appliedNorm hh U p).of_norm

/-- The limiting action is linear on all polynomial states, before
taking the graph closure. -/
def action : CorePoly n →ₗ[ℂ] H.E where
  toFun p := ∑' d, core hh U (polyQuant hbar (P.layer d) p)
  map_add' p q := by simp only [map_add, (P.applied hh U p).tsum_add (P.applied hh U q)]
  map_smul' c p := by
    simp only [map_smul, RingHom.id_apply]
    exact ((P.applied hh U p).hasSum.const_smul c).tsum_eq

theorem termsAction (d : ℕ) (p : CorePoly n) :
    core hh U (polyQuant hbar (P.terms d) p) =
      ∑ i ∈ Finset.range d, core hh U (polyQuant hbar (P.layer i) p) := by
  induction d with
  | zero => simp [terms, polyQuant]
  | succ d ih =>
    rw [terms, show ∀ a b : SymbolPoly n,
      polyQuant hbar (a ++ b) = polyQuant hbar a + polyQuant hbar b by
        intros; simp [polyQuant], LinearMap.add_apply, map_add, ih, Finset.sum_range_succ]

theorem jetLimit (p : CorePoly n) :
    Tendsto (fun d => core hh U (polyQuant hbar (P.jet d) p))
      atTop (𝓝 (P.action hh U p)) := by
  simp only [jet, P.termsAction hh U]
  exact ((P.applied hh U p).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)

theorem symmetric (p q : CorePoly n) :
    ⟪P.action hh U p, core hh U q⟫_ℂ = ⟪core hh U p, P.action hh U q⟫_ℂ :=
  tendsto_nhds_unique
    (((P.jetLimit hh U p).inner (𝕜 := ℂ) tendsto_const_nhds).congr fun d =>
      core_quant_symmetric hh U (P.jet d) p q)
    (tendsto_const_nhds.inner (𝕜 := ℂ) (P.jetLimit hh U q))

end Expansion
end QG.Cutoffs
