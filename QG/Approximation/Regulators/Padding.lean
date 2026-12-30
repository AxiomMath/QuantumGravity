import QG.Oscillator.Relative

/-! Volume I, `sp:I:ct:padding`. One divided coefficient radius for both relative errors,
before choosing the size of the radial addition. -/

noncomputable section
open Finset Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Geometry

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}

def radialOp (hbar : ℝ) (j : ℕ) : CoreOp n := weyl hbar (radiusSq n ^ j)

def errorRate (j : ℕ) : ℝ := (1 / 2 : ℝ)^(j+4)

theorem errorRate_pos (j : ℕ) : 0 < errorRate j := by unfold errorRate; positivity

theorem errorRate_sum : HasSum errorRate (1/8) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
    (by norm_num)).mul_right ((1/2 : ℝ)^4)
  rw [show errorRate = fun j => (1/2:ℝ)^j * (1/2:ℝ)^4 from funext fun j =>
    pow_add _ j 4]
  norm_num at h ⊢
  exact h

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

def quadratic (p : CorePoly n) : CoreOp n →ₗ[ℝ] ℝ where
  toFun T := (⟪core hh U p,core hh U (T p)⟫_ℂ).re
  map_add' T A := by rw [LinearMap.add_apply, map_add, inner_add_right, Complex.add_re]
  map_smul' t T := by
    rw [LinearMap.smul_apply, ← Complex.coe_smul, map_smul, inner_smul_right,
      Complex.re_ofReal_mul]
    rfl

theorem quadratic_apply (p : CorePoly n) (T : CoreOp n) :
    quadratic hh U p T = (⟪core hh U p,core hh U (T p)⟫_ℂ).re := rfl

theorem radial_form (j : ℕ) (p : CorePoly n) :
    quadratic hh U p (radialOp hbar j) =
      ∑ m ∈ ((polyBasis hh U).repr p).support,
        radialEigen hbar n j (level m) * ‖(polyBasis hh U).repr p m‖^2 := by
  rw [quadratic_apply, radialOp, radial_weight hh U, weight_form]

theorem radial_nonneg (j : ℕ) (p : CorePoly n) : 0 ≤ quadratic hh U p (radialOp hbar j) := by
  rw [radial_form]
  exact sum_nonneg fun _ _ => mul_nonneg (radialEigen_nonneg hh _ _ _) (sq_nonneg _)

theorem radial_lower (hn : 0 < n) (j : ℕ) (p : CorePoly n) :
    (hbar/2)^j * quadratic hh U p (weight hh U (powerWeight j)) ≤
      quadratic hh U p (radialOp hbar j) := by
  rw [quadratic_apply, weight_form, radial_form, Finset.mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (radialEigen_lower hh hn _ _) (sq_nonneg _)

theorem radial_norm_lower (hn : 0 < n) (j : ℕ) (p : CorePoly n) :
    (hbar/2)^j * ‖core hh U (weight hh U (powerWeight j) p)‖ ≤
      ‖core hh U (radialOp hbar j p)‖ := by
  rw [radialOp, radial_weight hh U]
  have hs := weight_norm_scaled_le hh U (s := (hbar/2)^j) (t := 1) (a := powerWeight j)
    (b := fun m => radialEigen hbar n j (level m)) zero_le_one (fun m => by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (powerWeight_pos _ _).le), one_mul]
      exact radialEigen_lower hh hn _ _) p
  rwa [abs_of_nonneg (by positivity), one_mul] at hs

/-- E includes the errors in both the odd and the even degree. -/
structure PairBound (j : ℕ) (E : CoreOp n) : Prop where
  form : ∀ p, |quadratic hh U p E| ≤ (1/2) * quadratic hh U p (radialOp hbar j)
  relative : ∀ p, ‖core hh U (E p)‖ ≤ errorRate j * ‖core hh U (radialOp hbar j p)‖

theorem divided_tolerance (hn : 0 < n) (j : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ q : SymbolPoly n, (∀ a ∈ q, a.2.length ≤ 2*j) →
      coeffNorm q ≤ δ → PairBound hh U j (polyQuant hbar q) := by
  obtain ⟨C,hC,hN⟩ := polyQuant_norm_bound hh U j
  obtain ⟨D,hD,hF⟩ := polyQuant_form_bound hh U j
  have hj := errorRate_pos j
  let a := (hbar/2)^j
  have ha : 0 < a := by unfold a; positivity
  refine ⟨min 1 (min (errorRate j * a / C) ((1/2) * a / D)), by positivity,
    min_le_left _ _, fun q hq he => ?_⟩
  obtain ⟨hc,hd⟩ := le_min_iff.mp (le_of_le_min_right he)
  rw [le_div_iff₀ hC, mul_comm] at hc
  rw [le_div_iff₀ hD, mul_comm] at hd
  constructor
  · intro p
    refine (Complex.abs_re_le_norm _).trans ((hF q hq p).trans ?_)
    apply (mul_le_mul_of_nonneg_right hd (sq_nonneg _)).trans
    rw [← powerWeight_form, mul_assoc]
    exact mul_le_mul_of_nonneg_left (radial_lower hh U hn j p) (by norm_num)
  · intro p
    refine (hN q hq p).trans ((mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (radial_norm_lower hh U hn j p) hj.le

namespace PairBound
variable {hh U} {j : ℕ} {E : CoreOp n} (h : PairBound hh U j E)
include h

theorem lower (p : CorePoly n) :
    (1/2) * quadratic hh U p (radialOp hbar j) ≤
      quadratic hh U p (radialOp hbar j + E) := by
  rw [map_add]
  linarith [(abs_le.mp (h.form p)).1]

theorem upper (p : CorePoly n) :
    quadratic hh U p (radialOp hbar j + E) ≤
      (3/2) * quadratic hh U p (radialOp hbar j) := by
  rw [map_add]
  linarith [(abs_le.mp (h.form p)).2]

theorem coercive (hn : 0 < n) (p : CorePoly n) :
    ((1/2) * (hbar/2)^j) * quadratic hh U p (weight hh U (powerWeight j)) ≤
      quadratic hh U p (radialOp hbar j + E) := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (radial_lower hh U hn j p)
    (by norm_num : (0:ℝ) ≤ 1/2)).trans (h.lower p)

theorem nonneg (p : CorePoly n) : 0 ≤ quadratic hh U p (radialOp hbar j + E) :=
  (mul_nonneg (by norm_num) (radial_nonneg hh U j p)).trans (h.lower p)

end PairBound
end QG.Approximation
