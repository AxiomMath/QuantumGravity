import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicWindowSum
import QG.Scalar.Scattering.Products.PoleRotation

/-! The energy and square-energy floors for the installed physical count cut. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Scattering QG.Scalar.Fields

set_option autoImplicit false
set_option maxHeartbeats 650000

variable {c : Constants} {N : ℕ}

def idealColourCutRadius (w : SplittingWindows N c) (n : ℕ) : ℝ := (2 : ℝ)^(w.d+n)

def idealColourCutCount (w : SplittingWindows N c) (n : ℕ) : ℕ :=
  ⌊(idealColourCutRadius w n)^2 * (w.J n)^(-1/8 : ℝ)⌋₊

def idealColourCutEdge (w : SplittingWindows N c) (n : ℕ) : ℝ :=
  c.hbar / (24 * idealColourCutRadius w n * wickVertexDyadicStageLength (w.J n))

theorem idealColourCut_radius_one (w : SplittingWindows N c) (n : ℕ) :
    1 ≤ idealColourCutRadius w n := one_le_pow₀ (by norm_num)

theorem idealColourCut_stage (w : SplittingWindows N c) (n : ℕ) :
    1 ≤ wickVertexDyadicStageLength (w.J n) ∧
    wickVertexDyadicStageLength (w.J n) ≤ 2 * (1 + idealColourCutRadius w n) :=
  ⟨(wickVertexDyadic_stagePrice (idealColourCut_radius_one w n) (w.stage n).1 (w.stage n).2).1,
    (wickVertexDyadic_stagePrice (idealColourCut_radius_one w n) (w.stage n).1 (w.stage n).2).2.1⟩

theorem idealColourCut_edge_pos (w : SplittingWindows N c) (n : ℕ) :
    0 < idealColourCutEdge w n := div_pos c.quantum
  (mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (idealColourCut_radius_one w n)))
    (zero_lt_one.trans_le (idealColourCut_stage w n).1))

/-- Above the common finite initial segment the physical count floor is
at least the square root of the annular radius. -/
theorem idealColourCut_active_radius (w : SplittingWindows N c) :
    ∃ A ≥ (1 : ℝ), ∀ {D : ℝ}, 0 ≤ D → ∀ n,
      idealColourCutEdge w n * ((idealColourCutCount w n : ℝ) + 1) ≤ D →
      1 + idealColourCutRadius w n ≤ A * (1+D)^2 := by
  obtain ⟨r₀, hLate⟩ := eventually_atTop.1 (wickVertexDyadic_firstFloor_late c.quantum)
  let A := 1 + max 1 r₀
  have hA : 1 ≤ A := by dsimp only [A]; linarith [le_max_left (1 : ℝ) r₀]
  refine ⟨A, hA, fun {D} hD n hFloor => ?_⟩
  let r := idealColourCutRadius w n
  have hD' : 1 ≤ (1+D)^2 := one_le_pow₀ (by linarith)
  by_cases hr : r₀ ≤ r
  · have hCount := (wickVertexDyadic_countFloors (j := w.J n) c.quantum.le
      (zero_lt_one.trans_le (idealColourCut_radius_one w n))
      (zero_lt_one.trans_le (idealColourCut_stage w n).1)).1
    have hSqrt : Real.sqrt r ≤ D :=
      (hLate r hr (w.J n) (w.stage n).1 (w.stage n).2).trans (hCount.trans hFloor)
    have hrD : r ≤ D^2 := (Real.sqrt_le_iff.mp hSqrt).2
    exact (add_le_add_right hrD 1).trans ((show 1+D^2 ≤ (1+D)^2 by nlinarith).trans
      (le_mul_of_one_le_left (sq_nonneg _) hA))
  · have hrA : 1 + r ≤ A := by
      dsimp only [A]
      gcongr
      exact (le_of_not_ge hr).trans (le_max_right _ _)
    exact hrA.trans (le_mul_of_one_le_right (zero_le_one.trans hA) hD')

private theorem idealColourCut_square_floor (w : SplittingWindows N c) (n : ℕ) :
    c.hbar^2 / (48^2 * (1+idealColourCutRadius w n)^3) ≤
      (idealColourCutEdge w n)^2 * ((idealColourCutCount w n : ℝ)+1) := by
  let r := idealColourCutRadius w n
  let ℓ := wickVertexDyadicStageLength (w.J n)
  have hr := idealColourCut_radius_one w n
  have hJ : 1 ≤ w.J n := by linarith [(w.stage n).1]
  have hJStage : w.J n ≤ 1 + Real.log (1+r) := (w.stage n).2
  have hJr : w.J n ≤ 1+r := hJStage.trans (by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1+r by linarith)])
  have hℓ := idealColourCut_stage w n
  have hJP : (w.J n)^(1/8 : ℝ) ≤ 1+r := by
    exact (Real.rpow_le_rpow_of_exponent_le hJ (by norm_num : (1/8 : ℝ) ≤ 1)).trans
      (by simpa only [Real.rpow_one] using hJr)
  have hDenom : (w.J n)^(1/8 : ℝ) * (24*ℓ)^2 ≤ 48^2*(1+r)^3 := by
    calc
      _ ≤ (1+r) * (24*(2*(1+r)))^2 := mul_le_mul hJP
        (pow_le_pow_left₀ (by have := hℓ.1; positivity) (mul_le_mul_of_nonneg_left hℓ.2 (by norm_num)) 2)
        (sq_nonneg _) (by linarith)
      _ = _ := by ring
  have hPos : 0 < (w.J n)^(1/8 : ℝ) * (24*ℓ)^2 := by
    have := hℓ.1
    positivity
  have hCount := (wickVertexDyadic_countFloors (j := w.J n) c.quantum.le
    (zero_lt_one.trans_le hr) (zero_lt_one.trans_le hℓ.1)).2
  calc
    _ ≤ c.hbar^2 / ((w.J n)^(1/8 : ℝ) * (24*ℓ)^2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hPos hDenom
    _ = c.hbar^2 * (w.J n)^(-1/8 : ℝ) / (24*ℓ)^2 := by
      rw [show (-1/8 : ℝ) = -(1/8 : ℝ) by ring, Real.rpow_neg (zero_le_one.trans hJ),
        ← div_eq_mul_inv, div_div]
    _ ≤ _ := hCount

/-- On the announced small square-energy test, each shell is below at
least one of the two actual count-cut floors, uniformly in the shell. -/
theorem idealColourCut_floors_eventually (w : SplittingWindows N c) :
    ∀ᶠ L : ℝ in atTop, ∀ n,
      L^(1/1000 : ℝ) < idealColourCutEdge w n * ((idealColourCutCount w n : ℝ)+1) ∨
      L^(-1/8 : ℝ) < (idealColourCutEdge w n)^2 * ((idealColourCutCount w n : ℝ)+1) := by
  obtain ⟨A, hA, hRadius⟩ := idealColourCut_active_radius w
  let δ := c.hbar^2 / (48^2 * A^3)
  have hδ : 0 < δ := by dsimp only [δ]; positivity [c.quantum]
  have hDecay : Tendsto (fun L : ℝ => 64 * L^(-(119/1000) : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 119/1000)).const_mul 64
  filter_upwards [eventually_ge_atTop (1 : ℝ), hDecay.eventually_lt_const hδ] with L hL hDecay n
  let D := L^(1/1000 : ℝ)
  have hD : 1 ≤ D := Real.one_le_rpow hL (by norm_num)
  by_cases hE : D < idealColourCutEdge w n * ((idealColourCutCount w n : ℝ)+1)
  · exact Or.inl hE
  · refine Or.inr ?_
    have hR := hRadius (zero_le_one.trans hD) n (le_of_not_gt hE)
    have hD₀ := zero_lt_one.trans_le hL
    have hp : (2*D)^6 = 64 * L^(6/1000 : ℝ) := by
      rw [mul_pow, ← Real.rpow_mul_natCast hD₀.le]
      norm_num [D]
    have hScale : L^(-1/8 : ℝ) * (1+D)^6 < δ := by
      calc
        _ ≤ L^(-1/8 : ℝ) * (2*D)^6 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 6)
            (Real.rpow_nonneg hD₀.le _)
        _ = 64 * L^(-(119/1000) : ℝ) := by rw [hp, mul_left_comm, ← Real.rpow_add hD₀]; norm_num
        _ < _ := hDecay
    have hLow : δ/(1+D)^6 ≤ (idealColourCutEdge w n)^2 * ((idealColourCutCount w n : ℝ)+1) := by
      refine le_trans ?_ (idealColourCut_square_floor w n)
      dsimp only [δ]
      rw [div_div]
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity [idealColourCut_radius_one w n])
      rw [mul_assoc, show (6 : ℕ) = 2*3 by decide, pow_mul, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [idealColourCut_radius_one w n]) hR 3)
        (sq_nonneg _)
    exact ((lt_div_iff₀ (by positivity)).mpr hScale).trans_le hLow

end QG.Scalar.Dynamics.Radiation
