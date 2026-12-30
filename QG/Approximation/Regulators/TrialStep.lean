import QG.Approximation.Regulators.Padding
import QG.Oscillator.Finite

/-! Preserve the two floors and a strict trial cap through the single switch, every even
intermediate degree and the last wall. -/

noncomputable section
open Finset Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Geometry

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}
  {hh : 0 < hbar} {U : H.E ≃ₗᵢ[ℂ] Osc n}

structure Reference (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) where
  r : CorePoly n
  unit : ‖core hh U r‖ = 1
  rate : ℝ
  positive : 0 < rate
  κ : ℝ
  Δ : ℝ
  gap : 0 < Δ

namespace Reference
variable (g : Reference hh U)

def floor (p : CorePoly n) : ℝ :=
  let v := core hh U p
  max (g.rate * quadratic hh U p (weight hh U (fun m => (level m : ℝ))))
    (g.κ * ‖v‖^2 + g.Δ * (‖v‖^2 - ‖⟪core hh U g.r,v⟫_ℂ‖^2))

def limit : ℝ := g.κ + g.Δ/8

structure Trial (T : CoreOp n) : Prop where
  lower : ∀ p, g.floor p ≤ quadratic hh U p T
  cap : quadratic hh U g.r T < g.limit

structure StrictTrial (T : CoreOp n) (j : ℕ) (c : ℝ) : Prop where
  pos : 0 < c
  lower : ∀ p, g.floor p + c * quadratic hh U p (weight hh U (powerWeight j)) ≤
    quadratic hh U p T
  cap : quadratic hh U g.r T < g.limit

variable {g} {T M : CoreOp n} {k u l : ℕ} {c μ : ℝ}

theorem StrictTrial.trial (h : g.StrictTrial T k c) : g.Trial T := by
  refine ⟨fun p => ?_,h.cap⟩
  apply (le_add_of_nonneg_right _).trans (h.lower p)
  rw [quadratic_apply, powerWeight_form]
  exact mul_nonneg h.pos.le (sq_nonneg _)

theorem Trial.coreTrial {q : SymbolPoly n} (h : g.Trial (polyQuant hbar q)) :
    CoreTrial hh U q g.r g.κ g.Δ :=
  ⟨g.gap, g.unit, h.cap.le, fun p => (le_max_right _ _).trans (h.lower p)⟩

theorem Trial.blend {χ : ℝ} (hχ : χ ∈ Set.Icc (0:ℝ) 1)
    (hm : g.Trial M) (ht : χ < 1 → g.Trial T) :
    g.Trial ((1-χ) • T + χ • M) := by
  rcases hχ.2.eq_or_lt with h|h
  · simpa [h] using hm
  have h0 := hχ.1
  refine ⟨fun p => ?_,?_⟩
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left ((ht h).lower p) (sub_nonneg.mpr h.le),
      mul_le_mul_of_nonneg_left (hm.lower p) h0]
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    linarith [mul_lt_mul_of_pos_left (ht h).cap (sub_pos.mpr h),
      mul_le_mul_of_nonneg_left hm.cap.le h0]

def padded (hbar : ℝ) (T : CoreOp n) (k l : ℕ) (μ : ℝ) (E : ℕ → CoreOp n) : CoreOp n :=
  T + μ • ∑ j ∈ Ioc k l, (radialOp hbar j + E j)

def cost (g : Reference hh U) (k u : ℕ) : ℝ :=
  (3/2) * ∑ j ∈ Ioc k u, quadratic hh U g.r (radialOp hbar j)

theorem cost_nonneg (g : Reference hh U) (k u : ℕ) : 0 ≤ g.cost k u :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => radial_nonneg hh U _ _)

theorem padded_cap_le (g : Reference hh U) (T : CoreOp n)
    {E : ℕ → CoreOp n} (hE : ∀ j ∈ Ioc k u, PairBound hh U j (E j))
    (hm : 0 < μ) (hlu : l ≤ u) :
    quadratic hh U g.r (padded hbar T k l μ E) ≤ quadratic hh U g.r T + μ * g.cost k u := by
  have hi : Ioc k l ⊆ Ioc k u := Ioc_subset_Ioc_right hlu
  rw [padded, map_add, map_smul, map_sum, smul_eq_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hm.le)
  rw [cost, Finset.mul_sum]
  exact (sum_le_sum fun j hj => (hE j (hi hj)).upper g.r).trans
    (sum_le_sum_of_subset_of_nonneg hi fun j _ _ =>
      mul_nonneg (by norm_num) (radial_nonneg hh U j g.r))

theorem Trial.padding (ht : g.Trial T) (hn : 0 < n)
    {E : ℕ → CoreOp n} (hE : ∀ j ∈ Ioc k u, PairBound hh U j (E j))
    (hm : 0 < μ) (hcost : quadratic hh U g.r T + μ * g.cost k u < g.limit)
    (hkl : k < l) (hlu : l ≤ u) :
    g.StrictTrial (padded hbar T k l μ E) l (μ * ((1/2) * (hbar/2)^l)) := by
  have hi : Ioc k l ⊆ Ioc k u := Ioc_subset_Ioc_right hlu
  refine ⟨by positivity,fun p => ?_,?_⟩
  · rw [padded, map_add, map_smul, map_sum, smul_eq_mul, mul_assoc]
    refine add_le_add (ht.lower p) (mul_le_mul_of_nonneg_left ?_ hm.le)
    have hl : l ∈ Ioc k l := mem_Ioc.mpr ⟨hkl,le_rfl⟩
    exact ((hE l (hi hl)).coercive hn p).trans
      (single_le_sum (fun j hj => (hE j (hi hj)).nonneg p) hl)
  · exact (padded_cap_le g T hE hm hlu).trans_lt hcost

theorem Trial.wall {q : SymbolPoly n} (ht : g.Trial (polyQuant hbar q))
    (b : Series) (d : ℕ)
    (hs : quadratic hh U g.r (polyQuant hbar q) +
      2 * b.wall d * quadratic hh U g.r (radialOp hbar (d/2+1)) < g.limit)
    (w : Wall) : g.Trial (polyQuant hbar (addWall b d w q)) := by
  have he : polyQuant hbar (addWall b d w q) = polyQuant hbar q +
      (w.val * b.wall d) • radialOp hbar (d/2+1) := by
    rw [addWall_quant]
    apply LinearMap.ext
    intro p
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, Complex.coe_smul]
    rfl
  have hw := w.property
  have hb := (b.confine d).1
  rw [he]
  refine ⟨fun p => ?_,?_⟩
  · rw [map_add, map_smul, smul_eq_mul]
    exact (ht.lower p).trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (zero_le_one.trans hw.1) hb.le) (radial_nonneg hh U _ p)))
  · rw [map_add, map_smul, smul_eq_mul]
    exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hw.2 hb.le) (radial_nonneg hh U _ _))) hs

end Reference
end QG.Approximation
