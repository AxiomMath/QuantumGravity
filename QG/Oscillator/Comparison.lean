import QG.Oscillator.Radial
import QG.Oscillator.WordBounds

/-! Diagonal comparison on the Hermite core, including the exact wall at all strengths. -/
noncomputable section
open Filter
open scoped InnerProductSpace

namespace QG.Oscillator
open ScalarModel QG.Geometry

variable {n : ℕ} {hbar : ℝ} {H : Hilbert}

def powerWeight (k : ℕ) (m : Occupation n) : ℝ := (1 + (level m : ℝ)) ^ k

theorem halfWeight_even (k : ℕ) : halfWeight (n := n) (2*k) = powerWeight k := by
  funext m
  rw [halfWeight, pow_mul, Real.sq_sqrt (by positivity), powerWeight]

theorem halfWeight_sq (k : ℕ) (m : Occupation n) : (halfWeight k m)^2 = powerWeight k m := by
  rw [← halfWeight_even, mul_comm, halfWeight, halfWeight, pow_mul]

theorem powerWeight_pos (k : ℕ) (m : Occupation n) : 0 < powerWeight k m := by
  unfold powerWeight
  positivity

theorem coeffNorm_nonneg (q : SymbolPoly n) : 0 ≤ coeffNorm q :=
  List.sum_nonneg fun x hx => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact abs_nonneg _

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n)

theorem weight_add (a b : Occupation n → ℝ) :
    weight hh U (fun m => a m + b m) = weight hh U a + weight hh U b := by
  apply (polyBasis hh U).ext
  intro m
  rw [LinearMap.add_apply, polyBasis_apply, weight_unitPoly, weight_unitPoly, weight_unitPoly,
    Complex.ofReal_add, add_smul]

theorem weight_scale (r : ℝ) (a : Occupation n → ℝ) :
    weight hh U (fun m => r * a m) = (r : ℂ) • weight hh U a := by
  apply (polyBasis hh U).ext
  intro m
  rw [LinearMap.smul_apply, polyBasis_apply, weight_unitPoly, weight_unitPoly, Complex.ofReal_mul,
    mul_smul]

theorem weight_shift (a : Occupation n → ℝ) (c : ℝ) (p : CorePoly n) :
    core hh U (weight hh U (fun m => a m + c) p) =
      core hh U (weight hh U a p) + (c : ℂ) • core hh U p := by
  rw [show (fun m : Occupation n => a m + c) = (fun m => a m + c * 1) by simp,
    weight_add, weight_scale, weight_one, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.one_apply, map_add, map_smul]

theorem weight_mul (a b : Occupation n → ℝ) :
    weight hh U (fun m => a m * b m) = weight hh U a * weight hh U b := by
  apply (polyBasis hh U).ext
  intro m
  rw [Module.End.mul_apply, polyBasis_apply, weight_unitPoly, weight_unitPoly, map_smul,
    weight_unitPoly, Complex.ofReal_mul, mul_comm, mul_smul]

theorem weight_norm_le {a b : Occupation n → ℝ} (h : ∀ m, |a m| ≤ b m) (p : CorePoly n) :
    ‖core hh U (weight hh U a p)‖ ≤ ‖core hh U (weight hh U b p)‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [weight_norm_sq, weight_norm_sq]
  apply Finset.sum_le_sum
  intro m _
  exact mul_le_mul_of_nonneg_right
    (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h m) 2) (sq_nonneg _)

theorem weight_norm_scaled_le {a b : Occupation n → ℝ} {s t : ℝ} (ht : 0 ≤ t)
    (h : ∀ m, |s * a m| ≤ t * b m) (p : CorePoly n) :
    |s| * ‖core hh U (weight hh U a p)‖ ≤ t * ‖core hh U (weight hh U b p)‖ := by
  have hc := weight_norm_le hh U h p
  rw [weight_scale, weight_scale, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul,
    norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg ht] at hc
  exact hc

theorem weight_form_le {a b : Occupation n → ℝ} (h : ∀ m, a m ≤ b m) (p : CorePoly n) :
    (⟪core hh U p, core hh U (weight hh U a p)⟫_ℂ).re ≤
      (⟪core hh U p, core hh U (weight hh U b p)⟫_ℂ).re := by
  rw [weight_form, weight_form]
  exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (h m) (sq_nonneg _)

theorem powerWeight_form (j : ℕ) (p : CorePoly n) :
    (⟪core hh U p, core hh U (weight hh U (powerWeight j) p)⟫_ℂ).re =
    ‖core hh U (weight hh U (halfWeight j) p)‖ ^ 2 := by
  simp only [weight_form, weight_norm_sq, halfWeight_sq]

/-- The full diagonal of the confining term of degree d+2. -/
def wallWeight (hbar : ℝ) (b : Series) (d : ℕ) (w : Wall) (m : Occupation n) : ℝ :=
  w.val * b.wall d * radialEigen hbar n (d/2+1) (level m)

theorem wall_quant (b : Series) (d : ℕ) (w : Wall) (q : SymbolPoly n) :
    polyQuant hbar (addWall b d w q) = polyQuant hbar q + weight hh U (wallWeight hbar b d w) := by
  rw [addWall_quant, radial_weight hh U]
  unfold wallWeight
  rw [weight_scale]

theorem wall_quant_core (b : Series) (d : ℕ) (w : Wall) (q : SymbolPoly n) (p : CorePoly n) :
    core hh U (polyQuant hbar (addWall b d w q) p) =
      core hh U (polyQuant hbar q p) + core hh U (weight hh U (wallWeight hbar b d w) p) := by
  rw [wall_quant hh U, LinearMap.add_apply, map_add]

include hh in
theorem wall_comparison (hn : 0 < n) (b : Series) (d : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (w : Wall) (m : Occupation n),
      c * powerWeight (d/2+1) m ≤ wallWeight hbar b d w m ∧
      wallWeight hbar b d w m ≤ C * powerWeight (d/2+1) m := by
  obtain ⟨A, hA, hu⟩ := radialEigen_upper hh n (d/2+1)
  have hb := (b.confine d).1
  refine ⟨b.wall d * (hbar / 2) ^ (d/2+1), 2 * b.wall d * A, by positivity, by positivity, ?_⟩
  intro w m
  have hw : 0 < w.val := zero_lt_one.trans_le w.property.1
  unfold wallWeight powerWeight
  rw [mul_assoc (b.wall d), mul_assoc (2 * b.wall d)]
  constructor
  · exact mul_le_mul (le_mul_of_one_le_left hb.le w.property.1)
      (radialEigen_lower hh hn _ _) (by positivity) (by positivity)
  · exact mul_le_mul (mul_le_mul_of_nonneg_right w.property.2 hb.le) (hu _)
      (radialEigen_nonneg hh _ _ _) (by positivity)

/-- Below a fixed total number there are only finitely many occupations. -/
theorem level_cofinite : Tendsto (level (n := n)) cofinite atTop := by
  refine tendsto_atTop.mpr fun r => ?_
  rw [eventually_iff, mem_cofinite]
  refine (Set.finite_Icc (0 : Occupation n) (fun _ => r)).subset fun m hm => ?_
  have hl : level m < r := lt_of_not_ge hm
  refine ⟨fun i => Nat.zero_le _, fun i => le_trans ?_ hl.le⟩
  exact Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem weight_cofinite {a : Occupation n → ℝ} {c : ℝ} (hc : 0 < c) (j : ℕ)
    (hl : ∀ m, c * powerWeight (j+1) m ≤ a m) : Tendsto a cofinite atTop := by
  refine tendsto_atTop_mono (f := fun m => c * (level m : ℝ)) ?_
    ((tendsto_natCast_atTop_atTop.comp level_cofinite).const_mul_atTop hc)
  intro m
  apply le_trans _ (hl m)
  apply mul_le_mul_of_nonneg_left _ hc.le
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by omega))

end QG.Oscillator
