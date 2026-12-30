import QG.Cutoffs.Series
import QG.Approximation.Regulators.BandCost
import QG.Oscillator.NumberScale

/-! A degree price controlling the entire symbol, separate odd and even terms, and every fixed output number graph on the algebraic Hermite core. -/

noncomputable section
open Finset Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Geometry

def HomogeneousList {n : ℕ} (d : ℕ) (q : SymbolPoly n) : Prop := ∀ a ∈ q, a.2.length = d

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
  (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

def graphCost (k d : ℕ) : ℝ :=
  (polyQuant_power_bound hh U k d).choose * (1 + (d:ℝ))^(2*d)

theorem graphCost_pos (k d : ℕ) : 0 < graphCost hh U k d :=
  mul_pos (polyQuant_power_bound hh U k d).choose_spec.1 (by positivity)

def degreePrice (d : ℕ) : ℝ :=
  Cutoffs.price d + (1 + (d:ℝ))^d + ∑ k ∈ range (d+1), graphCost hh U k d

theorem price_factorial (d : ℕ) :
    Cutoffs.price d ≤ degreePrice hh U d :=
  (le_add_of_nonneg_right (by positivity)).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => (graphCost_pos hh U _ d).le))

theorem price_pos (d : ℕ) : 0 < degreePrice hh U d :=
  lt_of_lt_of_le (by unfold Cutoffs.price; positivity) (price_factorial hh U d)

theorem price_ball (d : ℕ) : (1 + (d:ℝ))^d ≤ degreePrice hh U d :=
  (le_add_of_nonneg_left (by unfold Cutoffs.price; positivity)).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => (graphCost_pos hh U _ d).le))

theorem price_graph {k d : ℕ} (hk : k ≤ d) : graphCost hh U k d ≤ degreePrice hh U d := by
  unfold degreePrice
  refine (single_le_sum (f := fun k => graphCost hh U k d)
    (fun _ _ => (graphCost_pos hh U _ d).le) (mem_range.mpr (Nat.lt_succ_of_le hk))).trans ?_
  exact le_add_of_nonneg_left (by unfold Cutoffs.price; positivity)

theorem eventually_inBand (p : CorePoly n) : ∀ᶠ d in atTop, InBand hh U d p := by
  filter_upwards [eventually_ge_atTop (((polyBasis hh U).repr p).support.sup level)] with d hd
  exact fun _ hm => (le_sup (f := level) hm).trans hd

variable {hh U} {k d : ℕ} {p : CorePoly n}

theorem InBand.power_norm_le (hp : InBand hh U d p) (hk : k ≤ d) :
    ‖core hh U (weight hh U (powerWeight (k+d)) p)‖ ≤
      (1 + (d:ℝ))^(2*d) * ‖core hh U p‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [weight_norm_sq, mul_pow, core_norm_sq, mul_sum]
  refine sum_le_sum fun m hm => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (powerWeight_pos _ _).le ?_ 2) (sq_nonneg _)
  exact (pow_le_pow_left₀ (by positivity) (add_le_add_right (Nat.cast_le.mpr (hp m hm)) 1)
    (k+d)).trans (pow_le_pow_right₀ (by simp) (by omega))

def layerPrice (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (d : ℕ) (q : SymbolPoly n) : ℝ :=
  coeffNorm q * degreePrice hh U d

theorem layerPrice_nonneg (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (d : ℕ) (q : SymbolPoly n) :
    0 ≤ layerPrice hh U d q :=
  mul_nonneg (coeffNorm_nonneg _) (price_pos hh U _).le

theorem InBand.quant_le (hp : InBand hh U d p) (hk : k ≤ d) {q : SymbolPoly n}
    (hq : HomogeneousList d q) :
    ‖core hh U (weight hh U (powerWeight k) (polyQuant hbar q p))‖ ≤
      layerPrice hh U d q * ‖core hh U p‖ := by
  have h := (polyQuant_power_bound hh U k d).choose_spec
  refine (h.2 q (fun m hm => by rw [hq m hm]; omega) p).trans ?_
  refine (mul_le_mul_of_nonneg_left (hp.power_norm_le hk)
    (mul_nonneg h.1.le (coeffNorm_nonneg _))).trans ?_
  rw [← mul_assoc, mul_comm _ (coeffNorm q), mul_assoc (coeffNorm q)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (price_graph hh U hk) (coeffNorm_nonneg _)) (norm_nonneg _)

end QG.Approximation
